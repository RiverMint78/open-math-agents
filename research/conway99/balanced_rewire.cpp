#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <functional>
#include <iostream>
#include <numeric>
#include <string>
#include <utility>
#include <vector>
#ifdef _OPENMP
#include <omp.h>
#endif

constexpr int n = 99, k = 14;
using Rows = std::array<std::array<int, n>, n>;
struct Graph {
    Rows a{}, common{};
    int score = 0;
    void audit() {
        score = 0;
        for (int i = 0; i < n; i++) {
            if (a[i][i] || std::accumulate(a[i].begin(), a[i].end(), 0) != k)
                std::abort();
            for (int j = i + 1; j < n; j++) {
                if (a[i][j] != a[j][i])
                    std::abort();
                int c = std::inner_product(a[i].begin(), a[i].end(), a[j].begin(), 0);
                common[i][j] = common[j][i] = c;
                int d = c + a[i][j] - 2;
                score += d * d;
            }
        }
    }
    void write(const char *file) const {
        std::ofstream out(file);
        out << "{\"score\":" << score << ",\"adjacency\":[";
        for (int i = 0; i < n; i++) {
            if (i)
                out << ',';
            out << '[';
            int seen = 0;
            for (int j = 0; j < n; j++)
                if (a[i][j]) {
                    if (seen++)
                        out << ',';
                    out << j;
                }
            out << ']';
        }
        out << "]}\n";
    }
};
struct Move {
    int gain = 0;
    unsigned left = 0, right = 0;
    std::uint64_t visited = 0, covered = 0;
};
using Small = std::array<std::array<int, 28>, 28>;
// Reassign the outside vertices that meet exactly one of the two centers.
struct Bisection {
    int x, y, q;
    std::array<int, 28> v{};
    Small w{};
    Bisection(const Graph &g, int first, int second) : x(first), y(second), q(0) {
        for (int t = 0; t < n; t++)
            if (t != x && t != y && g.a[x][t] && !g.a[y][t])
                v[q++] = t;
        int count = q;
        for (int t = 0; t < n; t++)
            if (t != x && t != y && g.a[y][t] && !g.a[x][t])
                v[count++] = t;
        if (count != 2 * q || q > 14)
            std::abort();
        for (int i = 0; i < 2 * q; i++)
            for (int j = 0; j < i; j++) {
                int u = v[i], z = v[j];
                // Inside H, remove a former shared center if the endpoints came from the same side.
                int outside = g.common[u][z] - (i / q == j / q);
                w[i][j] = w[j][i] = 2 * outside + (3 - 2 * g.a[x][y]) * g.a[u][z];
            }
    }
    void apply(Graph &g, const Move &m) const {
        for (int i = 0; i < 2 * q; i++) {
            unsigned chosen = i < q ? m.left : m.right;
            if ((chosen >> (i % q)) & 1U) {
                int t = v[i];
                g.a[x][t] ^= 1;
                g.a[t][x] ^= 1;
                g.a[y][t] ^= 1;
                g.a[t][y] ^= 1;
            }
        }
    }
    Move best(std::vector<Move> *neighbors = nullptr, int minimum_gain = 1) const {
        Move answer;
        if (q == 0) {
            answer.covered = 1;
            return answer;
        }
        unsigned end = 1U << q;
        std::array<std::vector<unsigned>, 15> masks_by_size;
        std::vector<int> left_gain(end), right_gain(end);
        std::array<int, 14> left_linear{}, right_linear{};
        for (int i = 0; i < q; i++)
            for (int j = 0; j < q; j++) {
                left_linear[i] += w[i][j] - w[i][q + j];
                right_linear[i] += w[q + i][q + j] - w[q + i][j];
            }
        std::vector<std::array<int, 14>> cross_bonus(end);
        // Gain for moving a subset from one old side, and its interactions across sides.
        for (unsigned mask = 0; mask < end; mask++) {
            masks_by_size[std::popcount(mask)].push_back(mask);
            if (!mask)
                continue;
            unsigned previous = mask & (mask - 1);
            int first = std::countr_zero(mask);
            int left_change = left_linear[first], right_change = right_linear[first];
            for (unsigned bits = previous; bits; bits &= bits - 1) {
                int j = std::countr_zero(bits);
                left_change -= 2 * w[first][j];
                right_change -= 2 * w[q + first][q + j];
            }
            left_gain[mask] = left_gain[previous] + left_change;
            right_gain[mask] = right_gain[previous] + right_change;
            for (int j = 0; j < q; j++)
                cross_bonus[mask][j] = cross_bonus[previous][j] + 2 * w[first][q + j];
        }
        int half = q / 2;
        unsigned low = (1U << half) - 1;
        std::array<int, 128> low_mask_bonus{}, high_mask_bonus{};
        std::vector<int> right_penalties;
        for (int i = 0; i < q; i++)
            for (int j = 0; j < i; j++)
                right_penalties.push_back(2 * w[q + i][q + j]);
        std::sort(right_penalties.begin(), right_penalties.end());
        std::vector<int> smallest_penalty_sum(right_penalties.size() + 1);
        std::partial_sum(right_penalties.begin(), right_penalties.end(),
                         smallest_penalty_sum.begin() + 1);
        for (int r = 0; r <= q / 2; r++) {
            // Complementary assignments exchange the names of the two centers.
            auto &layer = masks_by_size[r];
            for (unsigned u : layer) {
                if (2 * r == q && (u & 1U) == 0)
                    continue;
                answer.covered += layer.size();
                if (neighbors && r == 0)
                    continue;
                // Upper bound the other side with its best r linear gains and cheapest pair
                // penalties.
                auto bound = cross_bonus[u];
                for (int j = 0; j < q; j++)
                    bound[j] += right_linear[j];
                std::sort(bound.begin(), bound.begin() + q, std::greater<int>());
                int cutoff = neighbors ? minimum_gain : answer.gain + 1;
                if (left_gain[u] + std::accumulate(bound.begin(), bound.begin() + r, 0) -
                        smallest_penalty_sum[r * (r - 1) / 2] <
                    cutoff)
                    continue;
                for (unsigned t = 1; t < (1U << half); t++)
                    low_mask_bonus[t] =
                        low_mask_bonus[t & (t - 1)] + cross_bonus[u][std::countr_zero(t)];
                for (unsigned t = 1; t < (1U << (q - half)); t++)
                    high_mask_bonus[t] =
                        high_mask_bonus[t & (t - 1)] + cross_bonus[u][half + std::countr_zero(t)];
                for (unsigned v : layer) {
                    int gain = left_gain[u] + right_gain[v] + low_mask_bonus[v & low] +
                               high_mask_bonus[v >> half];
                    if (neighbors && gain >= minimum_gain)
                        neighbors->push_back({gain, u, v});
                    if (gain > answer.gain) {
                        answer.gain = gain;
                        answer.left = u;
                        answer.right = v;
                    }
                }
                answer.visited += layer.size();
            }
        }
        return answer;
    }
    void audit(const Graph &g) const {
        if (q == 0)
            return;
        // Independent direct cost on deterministic, balanced rewirings.
        for (int r = 1; r <= q / 2; r++) {
            Move m;
            m.left = (1U << r) - 1;
            m.right = m.left << (q - r);
            int original_cut = 0, new_cut = 0;
            for (int i = 0; i < 2 * q; i++)
                for (int j = 0; j < i; j++) {
                    bool si = i < q, sj = j < q;
                    original_cut += (si != sj) * w[i][j];
                    si ^= (((i < q ? m.left : m.right) >> (i % q)) & 1U);
                    sj ^= (((j < q ? m.left : m.right) >> (j % q)) & 1U);
                    new_cut += (si != sj) * w[i][j];
                }
            Graph trial = g;
            apply(trial, m);
            trial.audit();
            if (trial.score - g.score != -2 * (new_cut - original_cut))
                std::abort();
        }
    }
};
#ifndef REWIRE_LIBRARY
int main(int argc, char **argv) {
    if (argc != 6) {
        std::cerr << "Expected input rows, output graph, rounds, first center-pair index, count\n";
        return 2;
    }
    std::ifstream data(argv[1]);
    Graph g;
    for (int i = 0; i < n; i++)
        for (int j = 0, v; j < k; j++) {
            if (!(data >> v) || v < 0 || v >= n)
                return 3;
            g.a[i][v] = 1;
        }
    g.audit();
    int rounds = std::stoi(argv[3]), start = std::stoi(argv[4]), count = std::stoi(argv[5]);
    std::vector<std::pair<int, int>> pairs;
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++)
            pairs.emplace_back(i, j);
    if (start < 0 || count <= 0 || start + count > int(pairs.size()))
        return 4;
    std::cout << "input " << g.score << " pairs " << count << " rounds " << rounds << std::endl;
    for (int round = 0; round < rounds; round++) {
        auto clock = std::chrono::steady_clock::now();
        std::vector<Move> moves(count);
#pragma omp parallel for schedule(dynamic, 2)
        for (int id = 0; id < count; id++) {
            auto [x, y] = pairs[start + id];
            Bisection job(g, x, y);
            if (id % 197 == 0)
                job.audit(g);
            moves[id] = job.best();
        }
        std::uint64_t covered = 0, visited = 0;
        int best = 0, improve = 0;
        for (int id = 0; id < count; id++) {
            covered += moves[id].covered;
            visited += moves[id].visited;
            if (moves[id].gain > moves[best].gain)
                best = id;
            if (moves[id].gain)
                ++improve;
        }
        auto [x, y] = pairs[start + best];
        auto m = moves[best];
        std::cout << "round " << round + 1 << " covered " << covered << " evaluated " << visited
                  << " improving_centers " << improve << " best_gain " << m.gain << " centers " << x
                  << ',' << y << " seconds "
                  << std::chrono::duration<double>(std::chrono::steady_clock::now() - clock).count()
                  << std::endl;
        if (!m.gain)
            break;
        int before = g.score;
        Bisection(g, x, y).apply(g, m);
        g.audit();
        if (g.score != before - 2 * m.gain)
            std::abort();
        g.write(argv[2]);
        std::cout << "verified loss " << g.score << std::endl;
    }
    std::cout << "terminal loss " << g.score << std::endl;
}
#endif

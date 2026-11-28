#define REWIRE_LIBRARY
#include "balanced_rewire.cpp"
#include <queue>
#include <unordered_set>

std::string encode(const Graph &g) {
    std::string code((n * (n - 1) / 2 + 7) / 8, '\0');
    int bit = 0;
    for (int i = 0; i < n; i++)
        for (int j = 0; j < i; j++, bit++)
            if (g.a[i][j])
                code[bit >> 3] =
                    char(static_cast<unsigned char>(code[bit >> 3]) | (1U << (bit & 7)));
    return code;
}
Graph decode(const std::string &key) {
    Graph g;
    int bit = 0;
    for (int i = 0; i < n; i++)
        for (int j = 0; j < i; j++, bit++)
            g.a[i][j] = g.a[j][i] = (static_cast<unsigned char>(key[bit >> 3]) >> (bit & 7)) & 1U;
    g.audit();
    return g;
}
int main(int argc, char **argv) {
    if (argc != 5) {
        std::cerr << "Expected rows, output graph, allowed score rise, state limit\n";
        return 2;
    }
    std::ifstream data(argv[1]);
    Graph root;
    for (int i = 0; i < n; i++)
        for (int j = 0, v; j < k; j++) {
            if (!(data >> v) || v < 0 || v >= n)
                return 3;
            root.a[i][v] = 1;
        }
    root.audit();
    int height = std::stoi(argv[3]), limit = std::stoi(argv[4]), best = root.score;
    if (height < 0 || height % 2 || limit < 1)
        return 4;
    std::vector<std::pair<int, int>> pairs;
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++)
            pairs.emplace_back(i, j);
    using Node = std::pair<int, std::string>;
    std::priority_queue<Node, std::vector<Node>, std::greater<Node>> queue;
    std::unordered_set<std::string> seen;
    // One representative of each complementary move suffices because every next center pair is
    // available.
    auto first = encode(root);
    seen.insert(first);
    queue.emplace(best, first);
    int scanned = 0;
    std::uint64_t moves_found = 0, covered = 0;
    std::cout << "input " << best << " height " << height << " state_limit " << limit << std::endl;
    while (!queue.empty() && scanned < limit && seen.size() < 50000) {
        auto [score, key] = queue.top();
        queue.pop();
        if (score > best + height)
            break;
        Graph g = decode(key);
        if (g.score != score)
            std::abort();
        std::vector<std::vector<Move>> moves(pairs.size());
        int minimum_gain = (score - best - height) / 2;
        std::uint64_t examined = 0;
#pragma omp parallel for schedule(dynamic, 8) reduction(+ : examined)
        for (int id = 0; id < int(pairs.size()); id++) {
            auto [x, y] = pairs[id];
            Bisection job(g, x, y);
            auto totals = job.best(&moves[id], minimum_gain);
            examined += totals.covered;
        }
        ++scanned;
        covered += examined;
        for (int id = 0; id < int(pairs.size()); id++) {
            if (moves[id].empty())
                continue;
            auto [x, y] = pairs[id];
            Bisection edit(g, x, y);
            for (const Move &m : moves[id]) {
                ++moves_found;
                int child = score - 2 * m.gain;
                if (child > best + height)
                    continue;
                edit.apply(g, m);
                std::string next = encode(g);
                if (seen.insert(next).second) {
                    queue.emplace(child, next);
                    if (child < best) {
                        Graph verified = g;
                        verified.audit();
                        if (verified.score != child)
                            std::abort();
                        best = child;
                        verified.write(argv[2]);
                        std::cout << "verified new loss " << best << " after " << scanned
                                  << " scans" << std::endl;
                    }
                }
                edit.apply(g, m);
            }
        }
        if (scanned % 40 == 0)
            std::cout << "scanned " << scanned << " seen " << seen.size() << " best " << best
                      << std::endl;
    }
    std::cout << "terminal loss " << best << " scanned " << scanned << " seen " << seen.size()
              << " nontrivial moves " << moves_found << " assignments covered " << covered
              << " queue " << queue.size() << std::endl;
}

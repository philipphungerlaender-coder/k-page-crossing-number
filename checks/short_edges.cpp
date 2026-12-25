// Question 2 of the paper: k-page drawings with few crossings, two ways to distribute the short edges.
// Compile:  g++ -O3 -o short_edges short_edges.cpp      Run:  ./short_edges k n S f mode
// Vertices 0..n-1. Pairs with distance <= S are short edges. Every page has f consecutive classes a + b = s of long edges.
// mode 0: the page of a short edge ab depends on b - a (Proposition 4, with f = 2 S + 1);
// mode 1: it depends on a + b: k blocks of consecutive classes, repeated with period 2 S.
// The program prints c = cr * n^2 / e^3. Examples with two pages:
//   ./short_edges 2 16000 80 160 0      ./short_edges 2 16000 80 149 1
#include <cstdio>
#include <cstdlib>
#include <vector>

int main(int argc, char** argv) {
    if (argc != 6) { std::puts("usage: short_edges k n S f mode"); return 1; }
    const long k = std::atol(argv[1]), n = std::atol(argv[2]), S = std::atol(argv[3]), f = std::atol(argv[4]), mode = std::atol(argv[5]);
    const long first = n - k * f / 2, period = 2 * S;          // the classes first, ..., first + k f - 1 are the long edges
    auto page = [&](long a, long b) -> long {                  // page of ab for a < b, or -1
        if (b - a <= S) return mode == 0 ? (b - a) % k : (a + b) % period * k / period;
        const long r = a + b - first;
        return r >= 0 && r < k * f ? r / f : -1;
    };
    double crossings = 0, edges = 0;
    for (long p = 0; p < k; p++) {
        std::vector<long> before(n, 0), behind(n, 0);          // before[b]: neighbours of b before a; behind[b]: neighbours of a behind b
        for (long a = 0; a < n; a++) {
            long x = 0;
            for (long b = n - 1; b > a; b--) { behind[b] = x; x += page(a, b) == p; }
            for (long b = a + 1; b < n; b++) {
                crossings += double(behind[b]) * before[b];
                const bool edge = page(a, b) == p;
                before[b] += edge;
                edges += edge;
            }
        }
    }
    std::printf("k = %ld, n = %ld, S = %ld, f = %ld, mode %ld: c = %.5f\n", k, n, S, f, mode, crossings * n * n / (edges * edges * edges));
}

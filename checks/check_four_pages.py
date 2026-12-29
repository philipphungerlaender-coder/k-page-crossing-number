"""The numbers of optimal drawings for four pages in Section 7 of the paper "The k-page crossing number of the complete graph".

Python standard library only. Run:  python3 check_four_pages.py
The program uses the description of all optimal drawings in Theorem 22 and the functions in check_optimal.py. It counts the optimal
4-page drawings of K_n for n = 13, 14, 15 with fixed vertices, and up to rotations, reflections and the order of the pages, and it
counts the crossings of every drawing. The pages of the sides of the n-gon are left out.
"""
import time

from check_optimal import Z, crosses, diagonals, moves, number_of_classes, numberings, pages_of

EXPECTED = {13: (3367, 135), 14: (73990, 2684), 15: (4530, 152)}


def main(k=4):
    start = time.time()
    for n, expected in EXPECTED.items():
        D = diagonals(n)
        cross = [sum(1 << j for j, g in enumerate(D) if j > i and crosses(f, g)) for i, f in enumerate(D)]
        drawings = moves(n, k, {pages_of(P, n, k) for P in numberings(n, k)})
        for pages in drawings:
            assert sum(pages) == (1 << len(D)) - 1 and sum(bin(cross[i] & G).count("1") for G in pages for i in range(len(D)) if G >> i & 1) == Z(k, n)
        found = (len(drawings), number_of_classes(D, drawings, n))
        assert found == expected
        print(f"n = {n}: {found[0]} optimal drawings, {found[1]} up to equivalence, all with {Z(k, n)} crossings ({time.time() - start:.0f} s)", flush=True)


if __name__ == "__main__":
    main()

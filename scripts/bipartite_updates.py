"""Change bit on a promised stream with one closed biclique birth per edit.

Rows and columns have separate zero-based domains. Empty shores are allowed.
The caller supplies missing cells with the one-birth promise. Checking that
promise by examining the old rectangle is outside the constant-time bound.
"""
from check_caps import butterflies, labels


class OneBirth:
    def __init__(self, rows, cols, edges, threshold=None):
        self.rows, self.cols = rows, cols
        self.threshold = threshold
        self.board = [[False]*cols for _ in range(rows)]
        for i, j in edges:
            self.board[i][j] = True
        self.rebuild()

    def rebuild(self):
        cells = {(i, j) for i, row in enumerate(self.board)
                 for j, value in enumerate(row) if value}
        levels = labels(cells, butterflies(cells))
        empty = self.rows*self.cols+1
        self.row_min = [empty]*self.rows
        self.col_min = [empty]*self.cols
        self.row_degree = [0]*self.rows
        self.col_degree = [0]*self.cols
        for (i, j), value in levels.items():
            self.include(i, j, value)

    def include(self, i, j, value):
        self.row_min[i] = min(self.row_min[i], value)
        self.col_min[j] = min(self.col_min[j], value)
        self.row_degree[i] += 1
        self.col_degree[j] += 1

    def insert(self, i, j):
        """Return any full-level change, or any flip at the chosen threshold."""
        if self.board[i][j]:
            raise ValueError('cell already present')
        cap = self.row_degree[i] * self.col_degree[j]
        test = cap if self.threshold is None else self.threshold
        changed = min(self.row_min[i], self.col_min[j]) < test <= cap
        self.board[i][j] = True
        if changed:
            self.rebuild()
        else:
            # In fixed-threshold mode the minima need only stay correct
            # after taking the comparison with this one threshold.
            self.include(i, j, cap)
        return changed

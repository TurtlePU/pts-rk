"""Research checker for PTSrk, PTScrk and PTScrk⁺. De Bruijn indices start at zero."""
from __future__ import annotations

from dataclasses import dataclass


@dataclass(frozen=True)
class Sort:
    rank: int


@dataclass(frozen=True)
class Var:
    index: int


@dataclass(frozen=True)
class Pi:
    domain: Term
    body: Term


@dataclass(frozen=True)
class Lam:
    domain: Term
    body: Term


@dataclass(frozen=True)
class App:
    function: Term
    argument: Term


Term = Sort | Var | Pi | Lam | App


def shift(t: Term, by: int, depth: int = 0) -> Term:
    match t:
        case Sort():
            return t
        case Var(i):
            return Var(i + by) if i >= depth else t
        case Pi(a, b) | Lam(a, b):
            return type(t)(shift(a, by, depth), shift(b, by, depth + 1))
        case App(f, x):
            return App(shift(f, by, depth), shift(x, by, depth))
    raise TypeError(t)


def apply_normal(f: Term, x: Term) -> Term:
    return substitute(f.body, x) if isinstance(f, Lam) else App(f, x)


def substitute(t: Term, arg: Term, depth: int = 0) -> Term:
    """Substitute into a normal form, contracting newly exposed applications."""
    match t:
        case Sort():
            return t
        case Var(i):
            if i == depth:
                return shift(arg, depth)
            return Var(i - 1) if i > depth else t
        case Pi(a, b) | Lam(a, b):
            return type(t)(substitute(a, arg, depth), substitute(b, arg, depth + 1))
        case App(f, x):
            return apply_normal(substitute(f, arg, depth), substitute(x, arg, depth))
    raise TypeError(t)


class Rejected(ValueError):
    """The claimed judgment is ill-formed or fails a typing rule."""


@dataclass(frozen=True)
class Classifiers:
    least: Term
    # None means exactly one normal classifier. Otherwise only the final
    # sort, underneath this many products, can be raised.
    flexible_depth: int | None = None

    def accepts(self, expected: Term) -> bool:
        least = self.least
        if self.flexible_depth is None:
            return least == expected
        for _ in range(self.flexible_depth):
            if not isinstance(expected, Pi) or expected.domain != least.domain:
                return False
            least, expected = least.body, expected.body
        return isinstance(expected, Sort) and expected.rank >= least.rank


def infer(t: Term, ctx: tuple[Term, ...] = (), *, cumulative: bool = True,
          all_sorts: bool = False
          ) -> tuple[Term, Classifiers]:
    """Return normal subject and classifiers in a well-formed normal context.

    PTScrk is the default. Use cumulative=False for PTSrk, all_sorts=True
    for PTScrk⁺. The latter keeps upward product formation.
    """
    if all_sorts and not cumulative:
        raise ValueError('PTScrk⁺ requires upward product formation')

    def child(u, scope=ctx):
        return infer(u, scope, cumulative=cumulative, all_sorts=all_sorts)

    match t:
        case Sort(r):
            if type(r) is not int or r < 0:
                raise Rejected('invalid rank')
            return t, Classifiers(Sort(0), 0 if all_sorts else None)
        case Var(i):
            if type(i) is not int or not 0 <= i < len(ctx):
                raise Rejected('unbound variable')
            return t, Classifiers(shift(ctx[-1-i], i+1))
        case Pi(a, b) | Lam(a, b):
            domain, a_types = child(a)
            if not isinstance(a_types.least, Sort):
                raise Rejected('binder annotation must have a sort')
            body, b_types = child(b, ctx + (domain,))
            if isinstance(t, Pi):
                if not isinstance(b_types.least, Sort):
                    raise Rejected('product codomain must have a sort')
                rank = max(a_types.least.rank + 1, b_types.least.rank)
                return Pi(domain, body), Classifiers(Sort(rank), 0 if cumulative else None)
            depth = b_types.flexible_depth
            return Lam(domain, body), Classifiers(Pi(domain, b_types.least),
                                                   None if depth is None else depth + 1)
        case App(f, x):
            fn, f_types = child(f)
            product = f_types.least
            if not isinstance(product, Pi):
                raise Rejected('operator must have a product type')
            arg, x_types = child(x)
            if not x_types.accepts(product.domain):
                raise Rejected('argument type mismatch')
            depth = f_types.flexible_depth
            return apply_normal(fn, arg), Classifiers(substitute(product.body, arg),
                                                       None if depth is None else depth - 1)
    raise TypeError(t)


def checks(t: Term, expected: Term, *, cumulative: bool = True,
           all_sorts: bool = False) -> bool:
    """Check a closed judgment, including formation of its claimed type."""
    try:
        normal_type, formation = infer(expected, cumulative=cumulative, all_sorts=all_sorts)
        if not isinstance(formation.least, Sort):
            return False
        return infer(t, cumulative=cumulative, all_sorts=all_sorts)[1].accepts(normal_type)
    except Rejected:
        return False

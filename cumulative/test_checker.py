import unittest

from checker import App, Classifiers, Lam, Pi, Sort, Var, checks, infer, shift


U = Sort
P = Pi(U(0), U(0))


def wrap(x):
    return Pi(P, shift(x, 1))


class CumulativeTests(unittest.TestCase):
    def test_spectra(self):
        for k in (0, 1, 2, 7, 2**64):
            self.assertEqual(checks(P, U(k)), k >= 1)
            self.assertEqual(checks(P, U(k), cumulative=False), k == 1)
            self.assertEqual(checks(U(37), U(k)), k == 0)

    def test_separation(self):
        family = Pi(U(2), U(0))
        premise = Pi(U(2), App(Var(1), wrap(Var(0))))
        claim = Pi(family, Pi(premise, App(Var(1), wrap(P))))
        witness = Lam(family, Lam(premise, App(Var(0), P)))
        self.assertTrue(checks(claim, U(2), cumulative=False))
        self.assertTrue(checks(witness, claim))
        self.assertFalse(checks(witness, claim, cumulative=False))

    def test_reduction_can_widen_the_spectrum(self):
        term = App(Lam(U(1), Var(0)), P)
        normal, types = infer(term)
        self.assertEqual(normal, P)
        self.assertEqual(types, Classifiers(U(1)))
        self.assertTrue(checks(term, U(1)))
        self.assertFalse(checks(term, U(2)))
        self.assertTrue(checks(normal, U(2)))

    def test_flexible_under_binders(self):
        fn = Lam(U(0), Lam(U(0), P))
        self.assertTrue(checks(fn, Pi(U(0), Pi(U(0), U(7)))))
        self.assertFalse(checks(fn, Pi(U(0), Pi(U(3), U(7)))))
        self.assertTrue(checks(App(App(fn, U(1)), U(2)), U(7)))
        self.assertFalse(checks(Lam(U(0), Var(0)), Pi(U(0), U(7))))

    def test_dependent_application_and_conversion(self):
        identity = Lam(U(0), Lam(Var(0), Var(0)))
        self.assertTrue(checks(App(App(identity, U(3)), P), U(3)))
        converted = App(Lam(U(0), Var(0)), U(2))
        self.assertTrue(checks(P, converted))
        self.assertFalse(checks(P, Lam(U(0), U(2))))
        self.assertFalse(checks(Var(0), U(0)))
        self.assertFalse(checks(App(U(0), U(0)), U(0)))

    def test_capture(self):
        # The free argument under the inner lambda remains the outer variable.
        term = Lam(U(0), App(Lam(U(0), Lam(U(0), Var(1))), Var(0)))
        self.assertEqual(infer(term)[0], Lam(U(0), Lam(U(0), Var(1))))


class AllSortsTests(unittest.TestCase):
    def test_literal_axioms(self):
        for i in (0, 1, 37, 2**64):
            for j in (0, 1, 2, 2**200):
                self.assertTrue(checks(U(i), U(j), all_sorts=True))
                self.assertEqual(checks(U(i), U(j)), j == 0)
        self.assertFalse(checks(P, U(0), all_sorts=True))
        with self.assertRaises(ValueError):
            infer(P, cumulative=False, all_sorts=True)

    def test_no_variable_promotion(self):
        identity = Lam(U(0), Var(0))
        self.assertFalse(checks(identity, Pi(U(0), U(1)), all_sorts=True))
        alias = App(identity, U(37))
        self.assertEqual(infer(alias, all_sorts=True), (U(37), Classifiers(U(0))))
        self.assertFalse(checks(alias, U(1), all_sorts=True))
        self.assertTrue(checks(U(37), U(1), all_sorts=True))

    def test_literal_under_dependent_binders(self):
        f = Lam(U(0), Lam(Var(0), U(42)))
        for j in (0, 1, 2**100):
            goal = Pi(U(0), Pi(Var(0), U(j)))
            self.assertTrue(checks(f, goal, all_sorts=True))
            self.assertEqual(checks(f, goal), j == 0)
            self.assertTrue(checks(App(App(f, U(3)), U(1)), U(j), all_sorts=True))
        self.assertFalse(checks(f, Pi(U(0), Pi(U(0), U(42))), all_sorts=True))

    def test_rank_two_detects_each_axiom(self):
        domain = U(0)
        for j in range(1, 8):
            family = Pi(U(j), U(0))
            premise = Pi(U(j), App(Var(1), Pi(domain, Var(1))))
            for i in (0, j, j+1, 2**64):
                claim = Pi(family, Pi(premise, App(Var(1), Pi(domain, U(i)))))
                proof = Lam(family, Lam(premise, App(Var(0), U(i))))
                self.assertTrue(checks(claim, U(2), cumulative=False))
                self.assertFalse(checks(claim, U(1), all_sorts=True))
                self.assertFalse(checks(proof, claim))
                self.assertTrue(checks(proof, claim, all_sorts=True))
                self.assertFalse(checks(
                    Lam(family, Lam(premise, App(Var(0), U(i+1)))), claim, all_sorts=True))
            domain = Pi(domain, U(0))

    def test_nonconservativity_of_same_witness_at_rank_zero(self):
        # Low-rank reflection permits changing the proof of the statement U₁.
        self.assertTrue(checks(U(1), U(0), cumulative=False))
        self.assertTrue(checks(U(0), U(1), all_sorts=True))
        self.assertFalse(checks(U(0), U(1)))
        self.assertTrue(checks(P, U(1), cumulative=False))


if __name__ == '__main__':
    unittest.main()

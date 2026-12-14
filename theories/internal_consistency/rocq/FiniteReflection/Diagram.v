From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require HSetoidSemantics.
From AppendixA Require FiniteModel.
From Robinson Require Import FiniteFold ModelDiagram.
From ModelData Require Lookup Table.
From ModelTruth Require Assignment Table.
From Uniform Require Language GroundLogic.
From FiniteReflection Require Import Reading Inference.
Import FirstOrder FunctionalSyntax ListNotations.
Module D := ModelData.Table.
Module A := ModelTruth.Assignment.
Module T := ModelTruth.Table.
Module M := AppendixA.FiniteModel.
Module Sema := Hw.HSetoidSemantics.
Local Abbreviation num := numeral.
Definition family := forall n, term n -> formula n.
Definition stable (F : family) := forall m n (s : Fin m -> term n) e,
 fsubst s (F m e) = F n (tsubst s e).
Definition all_at (F : family) n b e :=
 universal (implication (less_equal (variable fzero) (num b))
   (F (S n) (push (num b) (variable fzero) (num e)))).

Lemma at_equal (F : family) (stableF : stable F) n G (e t : term n) :
 derives G (equal e t) -> derives G (F n e) -> derives G (F n t).
Proof. intros eq h. pose (B := F (S n) (variable fzero)).
 assert (inst : forall x, instantiate B x = F n x) by (intro; unfold B,instantiate; apply stableF).
 rewrite <-inst. eapply equality_replace; [exact eq|now rewrite inst]. Qed.

Lemma value_push {n} G b i e :
 @derives n G (equal (push (num b) (num i) (num e)) (num (i + e * S b))).
Proof.
 exact (GroundLogic.ground_term G (fun _=>0)
   (Language.Plus (Language.N i) (Language.Times (Language.N e) (Language.Next (Language.N b))))).
Qed.
Lemma all_yes F (ok : stable F) n G b e :
 (forall m J i, i <= b -> derives J (F m (num (i + e * S b)))) ->
 derives G (all_at F n b e).
Proof.
 intros get; apply universal_intro,implication_intro.
 set (B := F (S(S n)) (push (num b) (variable fzero) (num e))).
 assert (inst : forall x, instantiate B x = F (S n) (push (num b) x (num e))).
 { intro; unfold B,instantiate; rewrite ok. unfold push;cbn [tsubst fin_match]; now rewrite !subst_numeral. }
 rewrite <-(inst (variable fzero)). apply (bound_instance _ b); [apply here_rule|].
 intros i hi;rewrite inst. eapply at_equal; [exact ok|apply eq_sym_rule,value_push|auto].
Qed.
Lemma all_no F (ok : stable F) n G b e i (hi : i <= b) :
 (forall m J, derives J (neg (F m (num (i + e * S b))))) ->
 derives G (neg (all_at F n b e)).
Proof.
 intro get;apply implication_intro.
 pose proof (universal_elim _ _ _ (num i) (here_rule G (all_at F n b e))) as h.
 unfold instantiate in h;cbn [fsubst tsubst] in h; rewrite ok in h.
 unfold push in h; cbn [tsubst fin_match] in h; rewrite !subst_numeral in h.
 eapply implication_elim; [apply get|].
 eapply at_equal; [exact ok|apply value_push|].
 eapply implication_elim; [exact h|now apply numeral_order].
Qed.

Definition atom_table k L {n} := @num n (D.payload L (T.truth k)).
Definition row_read k L p : family := fun n env =>
 read (num (D.top k)) (num (D.period L)) (atom_table k L) env p.
Definition row_test k L g : family := fun n env =>
 test (num (D.top k)) (num (D.period L)) (atom_table k L) env g.
Lemma read_stable k L p : stable (row_read k L p).
Proof. intros ? ? ? ?;unfold row_read,atom_table;now rewrite read_sub,!subst_numeral. Qed.
Lemma test_stable k L g : stable (row_test k L g).
Proof. intros ? ? ? ?;unfold row_test,atom_table;now rewrite test_sub,!subst_numeral. Qed.
Fixpoint budget k d g := match g with
 | leaf p => T.room k d p | fork l r => Nat.max (budget k d l) (budget k d r)
 | bind l => budget k (S d) l end.
Lemma radix k : S (D.top k) = D.size k.
Proof. unfold D.top; pose proof (A.radix k);lia. Qed.
Lemma next k d e i (bound : e < D.size k ^ d) (hi : i <= D.top k) :
 i + e * S (D.top k) < D.size k ^ S d.
Proof. rewrite radix; apply D.top_spec in hi; cbn [Nat.pow]; nia. Qed.
Lemma valuation k e i (hi : i <= D.top k) j :
 A.get k (i + e * S (D.top k)) j =
 Sema.hs_extend (M.model k) (M.box k i) (A.get k e) j.
Proof. rewrite radix, <-A.extend. unfold A.push. now rewrite M.unbox by (apply D.top_spec;exact hi). Qed.
Lemma atom k L p d e n G (room : T.room k d p <= L) (word : e < D.size k ^ d) :
 reports G (@Lookup.cell n L (T.truth k) (num (T.id p)) (num e)) (T.den k e p).
Proof.
 pose proof (T.here k d p);pose proof (T.ceiling L).
 pose proof (@Lookup.ground n G L (T.truth k) (T.id p) e ltac:(lia) ltac:(lia)) as cell.
 pose proof (T.actual k p e) as corr. destruct (T.truth k (T.id p) e); split; intros; intuition discriminate.
Qed.

Theorem report k L p : forall d e n G, T.room k d p <= L -> e < D.size k ^ d ->
 reports G (row_read k L p n (num e)) (T.den k e p).
Proof.
 induction p as [a b|r a|r a b|r a b c|p ih q jh|p ih|p ih]; intros d e n G fit word;
 try solve [apply (atom k L _ d);assumption].
 - cbn [T.room] in fit. apply imp_report;[apply M.sat_dec|apply (ih d);lia|apply (jh d);lia].
 - cbn [T.room] in fit. apply imp_report;[apply M.sat_dec|apply (ih d);lia|apply false_report].
 - cbn [T.room] in fit. unfold row_read,atom_table; cbn [read]; unfold raise; rewrite !rename_numeral.
   split.
   + intros every. apply (all_yes (row_read k L p) (read_stable _ _ _)).
     intros m J i hi. apply (proj1 (ih (S d) _ m J ltac:(lia) (next _ _ _ _ word hi))).
     unfold T.den; apply (proj2 (Sema.hs_formula_denote_ext (M.model k) _ _ p (valuation k e _ hi))).
     apply every.
   + intros fail. destruct (ModelDiagram.counterexample k (A.get k e) p fail) as [x bad].
     pose proof (M.bound k x) as bound. assert (hi : M.val k x <= D.top k) by (apply D.top_spec;exact bound).
     apply (all_no (row_read k L p) (read_stable _ _ _) _ _ _ _ _ hi).
     intros m J. apply (proj2 (ih (S d) _ m J ltac:(lia) (next _ _ _ _ word hi))).
     unfold T.den;rewrite (Sema.hs_formula_denote_ext (M.model k) _ _ p (valuation k e _ hi)).
     replace (M.box k (M.val k x)) with x;[exact bad|apply M.ext;now rewrite M.unbox].
Qed.

Theorem admission k L g (authentic : genuine g) : forall d e n G,
 budget k d g <= L -> e < D.size k ^ d -> derives G (row_test k L g n (num e)).
Proof.
 induction g as [a|l ih r jh|g ih]; intros d e n G fit word.
 - apply (proj1 (report _ _ _ _ _ n G fit word)).
   destruct authentic as [tag ax]. exact (M.base_model k tag a ax (A.get k e)).
 - destruct authentic as [left right]. cbn [budget] in fit.
   apply conjunction_intro; [apply (ih left d)|apply (jh right d)];lia.
 - unfold row_test,atom_table;cbn [test];unfold raise;rewrite !rename_numeral.
   apply (all_yes (row_test k L g) (test_stable _ _ _)).
   intros m J i hi;apply (ih authentic (S d));[exact fit|now apply next].
Qed.
Print Assumptions report.
Print Assumptions admission.

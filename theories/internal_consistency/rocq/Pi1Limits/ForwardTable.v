(** Any Boolean assignment to atomic syntax can be packed in a diagram with
    top zero. All assignments then have word zero, even beneath binders. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Interpretation_of_R.functional Require DirectRTheorem7.
From Interpretation_of_R Require DirectRStructural.
From PTSrk.Combinatory Require NativeCanonicity.
From Hw Require Syntax.
From Robinson Require Import FiniteFold ModelDiagram.
From ModelData Require Lookup.
From ModelTruth Require Table.
From FiniteReflection Require Reading Diagram Specialize.
From CutTransfer Require Prefix Transfer.
Import FirstOrder FunctionalSyntax ListNotations.
Module H := Hw.Syntax.
Unset Implicit Arguments.

Section One.
Variable atom : H.formula -> bool.
Fixpoint eval p := match p with
 | H.All q => eval q
 | H.Not q => negb (eval q)
 | H.Imp a b => implb (eval a) (eval b)
 | a => atom a end.
Definition cells i (_:nat) := match Table.decode i with Some p=>atom p|None=>false end.
Definition read L : H.formula -> Diagram.family := fun p n env =>
 Reading.read (numeral 0) (numeral (Diagram.D.period L))
   (numeral (Diagram.D.payload L cells)) env p.
Lemma stable L p : Diagram.stable (read L p).
Proof. intros k n s env;unfold read;now rewrite Reading.read_sub,!subst_numeral. Qed.

Fixpoint space p := match p with
 | H.All q | H.Not q => space q
 | H.Imp a b => Nat.max (space a) (space b)
 | a => Table.id a end.

Lemma atom_report n G L a (fit:Table.id a<=L) :
 @reports n G (Lookup.cell L cells (numeral (Table.id a)) (numeral 0)) (atom a=true).
Proof.
 pose proof (Table.ceiling L) as room.
 pose proof (@Lookup.ground n G L cells (Table.id a) 0 ltac:(lia) ltac:(lia)) as h.
 unfold cells at 1 in h; rewrite Table.decode_id in h.
 destruct (atom a); split; intros; cbn [Lookup.literal] in *; intuition discriminate.
Qed.

Lemma report p : forall L n G, space p<=L -> @reports n G (read L p n (numeral 0)) (eval p=true).
Proof.
 induction p as [a b|r a|r a b|r a b c|p ih q jh|p ih|p ih]; intros L n G fit;
 try solve [apply atom_report,fit].
 - cbn [space] in fit.
   pose proof (@imp_report n G _ _ _ _ (Bool.bool_dec (eval p) true)
     (ih L n G ltac:(lia)) (jh L n G ltac:(lia))) as h.
   change (reports G (implication (read L p n (numeral 0)) (read L q n (numeral 0)))
     (implb (eval p) (eval q)=true)).
   destruct h as [yes no]; split.
   + intro ok;apply yes;now apply implb_true_iff.
   + intros denied;apply no;intro yes_imp;apply denied;now apply implb_true_iff.
 - pose proof (@imp_report n G _ _ _ _ (Bool.bool_dec (eval p) true)
     (ih L n G fit) (false_report G)) as h.
   change (reports G (neg (read L p n (numeral 0))) (negb (eval p)=true)).
   destruct (eval p); split; intros; destruct h; intuition discriminate.
 - unfold read at 1; cbn [Reading.read];unfold Reading.raise;rewrite !rename_numeral.
   change (reports G (Diagram.all_at (read L p) n 0 0) (eval p=true)).
   split.
   + intro yes;apply (Diagram.all_yes _ (stable L p)).
     intros k J i hi;replace i with 0 by lia;exact (proj1 (ih L k J fit) yes).
   + intro no;apply (Diagram.all_no _ (stable L p) _ _ _ _ 0 ltac:(lia)).
     intros k J;exact (proj2 (ih L k J fit) no).
Qed.

Theorem reject p (default:atom Prefix.default_atom=true)(bad:eval p=false) :
 @derives 0 [] (neg (Reading.close (Prefix.stage 0) p)).
Proof.
 pose(L:=Nat.max (Table.id Prefix.default_atom) (space p)).
 apply implication_intro.
 pose proof (@Specialize.specialize_diagram (Prefix.stage 0) p _
   (numeral 0) (numeral (Diagram.D.period L)) (numeral (Diagram.D.payload L cells))
   (here_rule [] _)) as use.
 pose proof (proj1 (report Prefix.default_atom L 0 [Reading.close (Prefix.stage 0) p] (Nat.le_max_l _ _)) default) as base.
 exact (implication_elim _ _ _ _ (proj2 (report p L 0 _ (Nat.le_max_r _ _)) ltac:(congruence))
   (implication_elim _ _ _ _ use base)).
Qed.
Theorem empty_at_zero p (default:atom Prefix.default_atom=true)(bad:eval p=false) :
 ~inhabited (Transfer.closed_at (Transfer.diagram_type 0 p)).
Proof.
 intros [[t typed]]. destruct (DirectRTheorem7.Theorem7.effective_deduction _ (reject p default bad)) as [u negated].
 exact (NativeCanonicity.NativeCanonicity.void_empty (PTSrk.Syntax.app u t)
   (DirectRStructural.Structural.arrow_application _ _ _ _ _ negated typed)).
Qed.
End One.
Print Assumptions report.
Print Assumptions empty_at_zero.

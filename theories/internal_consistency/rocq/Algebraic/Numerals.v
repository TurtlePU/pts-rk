(** The selected ordinal column is kept under arbitrary changes of world.
    Its witness is placed at the current fresh name of the source formula. *)
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Syntax Theories.
From Robinson Require Import FiniteFold.
From Stdlib Require Import Arith.PeanoNat.
From Uniform Require Import Language.
From UniformTarget Require Cut.
From ModelChoice Require Selected.
From SelectedModel Require Certificate.
From ModelQuery Require Import World.
From OrdinalTable Require Board Binders Read.
From Algebraic Require Admission Domain Lines.
Import FirstOrder FunctionalSyntax.
Module T := Hw.Theories.
Module L := TableHierarchy.Language.
Local Abbreviation lhs h := (conjunction_left _ _ _ _ h).
Local Abbreviation rhs h := (conjunction_right _ _ _ _ h).
Local Abbreviation v0 := (variable fzero).

Lemma at_names {n} G (e v:nat->term n) i fresh names
    (align:Binders.agrees e v) (table:derives G(Board.table e))
    (score:derives G(less_equal (numeral i)(e 0))) :
  derives G(Binders.read v (L.interpret (Hw.Syntax.Ex(T.numeral i)) fresh names)).
Proof.
  eapply (Binders.open_cell G e (numeral i) _ _ (conjunction_intro _ _ _ _ table score) table score).
  intros J kept cell. rewrite Binders.read_ren, rename_numeral in *.
  change (derives J(conjunction (frename fsucc(Board.table e))
           (less_equal(trename fsucc(numeral i))(trename fsucc(e 0))))) in kept.
  rewrite Board.table_ren,rename_numeral in kept.
  pose (v':=Board.raised v). pose (e':=Board.raised e).
  pose (match_fields:=Binders.raised_ok e v align).
  apply (Binders.witness J v' fresh (L.interpret (T.numeral i) (S fresh)(L.push fresh names)) v0).
  - unfold v'; rewrite (proj1 match_fields). exact (lhs cell).
  - apply (Read.numeral i _ _ e'); [cbn;apply PeanoNat.Nat.lt_succ_diag_r|apply Binders.set_ok;exact match_fields|].
    change (derives J(Read.state e' i (Binders.slot (set v' (Binders.reg fresh) v0) fresh))).
    rewrite Binders.set_new. exact (conjunction_intro _ _ _ _ (lhs kept)
                              (conjunction_intro _ _ _ _ (rhs kept) cell)).
Qed.

Theorem numeral {n} G (b:term n) xs i (chosen:Admission.report G b xs) :
  Lines.valid (Domain.world G xs) (Hw.Syntax.Ex (T.numeral i)).
Proof.
  intros j f v fresh names physical _ _.
  pose (e:=Selected.registers xs). pose (e':=fun k=>trename(ren f)(e k)).
  apply (at_names (ctx j) e' v i fresh names).
  - destruct physical as [top [period [mem _]]].
    unfold Binders.agrees. repeat split; etransitivity; [eassumption|symmetry;apply (fields f 0)|
      eassumption|symmetry;apply (fields f 5)|eassumption|symmetry;apply (fields f 6)].
  - pose proof (rhs (proj1 (Admission.certificates G b xs chosen))) as certified.
    pose proof (transport f (Board.table e) certified) as carried.
    unfold Board.table in *. erewrite Cut.template_ren in carried;[exact carried|reflexivity].
  - pose proof (transport f (less_equal (FunctionalSyntax.numeral i)(e 0))
                  (Admission.cofinal G b xs chosen i)) as cap.
    cbn [frename] in cap. now rewrite rename_numeral in cap.
Qed.
Print Assumptions at_names.
Print Assumptions numeral.

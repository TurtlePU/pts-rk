(** Ordinary EA deductions of the literal classifier matrix, with the
    margin and axiom stage existential only on the recovery side. *)
From Stdlib Require Import Bool.Bool.
From Hw Require Import Theories Hilbert.
From CutTransfer Require Prefix Transfer.
From Pi1Limits Require Origin.
From Pi1Limits Require Export FiniteCostReadEmbedding.
Unset Implicit Arguments.

Definition diagram phi m b:=reading(Prefix.stage b)(full_nat_translation m phi).

Theorem at_stage (classic:h_classical) phi (legal:pi1_pred_sentenceb phi=true) m b:
 Provable TEA(Imp(diagram phi m b)(ea_superexp_translation phi)).
Proof.
 set(s:=ea_superexp_translation phi);set(d:=diagram phi m b).
 pose proof(FiniteCostReadEA.transport classic b m phi legal)as denial.
 change(Provable TEA(Imp(Not s)(Not d)))in denial.
 pose proof(provable_language denial)as lang.
 change(formula_wf TEA s && formula_wf TEA d=true)in lang.
 apply andb_true_iff in lang as [ws wd].
 apply(D_MP (p:=Imp(Not s)(Not d)));[|exact denial].
 apply(D_Ax(LC s d));unfold axiom_formula;cbn [raw_axiom formula_wf].
 now rewrite ws,wd.
Qed.

Theorem cut_exact (classic:h_classical) phi (legal:pi1_pred_sentenceb phi=true):
 Provable TEA(ea_superexp_translation phi) <-> exists m b,Provable TEA(diagram phi m b).
Proof.
 split.
 - intro cut;destruct(proj1(Origin.cut_exact classic phi legal)cut)as [m [b source]].
   exists m,b;exact(embed classic _ _ source).
 - intros [m [b ordinary]];exact(D_MP(at_stage classic phi legal m b)ordinary).
Qed.

Theorem arbitrary_pts (classic:h_classical) phi (legal:pi1_pred_sentenceb phi=true):
 (forall m b,Transfer.closed_at(Transfer.classifier phi m b) -> Provable TEA(ea_superexp_translation phi))
 <->
 (forall m b,Transfer.closed_at(Transfer.classifier phi m b) -> exists m' b',Provable TEA(diagram phi m' b')).
Proof.
 split;intros recover m b inhabitant;apply(cut_exact classic phi legal),(recover m b),inhabitant.
Qed.
Print Assumptions at_stage.
Print Assumptions cut_exact.
Print Assumptions arbitrary_pts.

(** The installed offset checker imports the original rows of the first
    table. The height checker is the independent second table. *)
From Stdlib Require Import Lists.List.
From ManuscriptCutOffset Require Allocate.
From ManuscriptFormationHeight Require Depth.
From PTSrk.SelfConsistency Require Import ArithmeticPositiveModelTelescope ArithmeticClauseFormula ArithmeticQuantifierBlocks
 ArithmeticOffsetShiftProgram ArithmeticCheckerFacts ArithmeticEquality ArithmeticLogicalDeductions.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticPositiveModelTelescope.ArithmeticPositiveModelTelescope.
Local Abbreviation rn:=rename_term.
Definition requests Q V U:=[original Q;relative Depth.program(up 1 V) Zero Zero;
 relative ArithmeticOffsetShiftProgram.program (up 2 U)(Var 1)(Succ(up 2 Q))].
Definition models Q V U S H K:=And(model Q S(Succ Q))(And(Depth.model V H)
 (ArithmeticOffsetShiftProgram.model U S(Succ Q)K(Succ U))).
Local Ltac normalize h:=unfold raise in h;rewrite Allocate.and_ren in h;apply and_right in h;
 first[rewrite original_certificate,model_rename in h|rewrite relative_certificate,relative_model_rename in h];
 cbn [List.length] in h;unfold up,shift_term in h;
 repeat first[rewrite ArithmeticEquality.rename_term_comp in h|progress cbn [rename_term] in h];exact h.
Lemma installed G Q V U (ht:derives G(certificates(requests Q V U))):derives G(models
 (up 3 Q)(up 3 V)(up 3 U)(Var 2)(Var 1)(Var 0)).
Proof.
 unfold requests in ht;apply and_intro.
 - pose proof(and_left _ _ _ ht)as h;normalize h.
 - apply and_intro.
   + pose proof(and_left _ _ _(and_right _ _ _ ht))as h;normalize h.
   + pose proof(and_left _ _ _(and_right _ _ _(and_right _ _ _ ht)))as h;normalize h.
Qed.
Theorem open_tables G Q V U Z (use:forall J f,(forall F,derives G F->derives J(rename_formula f F))->forall S H K,
 derives J(models(rn f Q)(rn f V)(rn f U)S H K)->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(use_certificates G(requests Q V U)Z).
 refine(use _ (fun i=>3+i) _ (Var 2)(Var 1)(Var 0) _).
 - intros F h;apply under;exact(push(requests Q V U)G F h).
 - apply installed,here.
Qed.
Print Assumptions open_tables.

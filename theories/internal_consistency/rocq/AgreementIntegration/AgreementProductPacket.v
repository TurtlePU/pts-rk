(** A bounded object-EA conclusion for product projection. The four recursive
    erasures have the source Code width. Each signed proof has its own
    receiver width. The codomain equation is at successor depth. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticLogicalDeductions ArithmeticBoundedQuantifierBlocks ArithmeticBoundedBlockSubstitution ArithmeticLocalAssignments
 ArithmeticClauseFormula ArithmeticBoundedClauseSyntax ArithmeticDigitSubstitution ArithmeticDiscreteOrder.
From ManuscriptArithmeticTyping Require Import ErasureFunctionViews.
From AgreementIntegration Require Import AgreementApplicationResult AgreementSymbolicProjection.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticLocalAssignments.ArithmeticLocalAssignments.
Local Abbreviation block:=ArithmeticBoundedQuantifierBlocks.exists_block.
Local Abbreviation up:=ArithmeticClauseFormula.up.
Local Abbreviation rn:=rename_term.
Local Abbreviation st:=subst_term.
Lemma witness_sub V H n s t f:subst_formula f(witness V H n s t)=witness(st f V)(st f H)(st f n)(st f s)(st f t).
Proof. unfold witness,BEx;cbn [subst_formula];rewrite row_sub,!ArithmeticDigitSubstitution.lift_shift;reflexivity. Qed.

Definition rows V H I P J Q n A B C D AA BB CC DD:=
 And(erases V H n A AA)(And(erases V H n C CC)
 (And(erases V H (Succ n) B BB)(And(erases V H (Succ n) D DD)
 (And(witness I P n AA CC)(witness J Q(Succ n)BB DD))))).
Definition fields V H I P J Q n A B C D:=
 block 4 V(rows(up 4 V)(up 4 H)(up 4 I)(up 4 P)(up 4 J)(up 4 Q)(up 4 n)
 (up 4 A)(up 4 B)(up 4 C)(up 4 D)(Var 3)(Var 2)(Var 1)(Var 0)).
Lemma rows_sub V H I P J Q n A B C D AA BB CC DD f:
 subst_formula f(rows V H I P J Q n A B C D AA BB CC DD)=
 rows(st f V)(st f H)(st f I)(st f P)(st f J)(st f Q)(st f n)(st f A)(st f B)(st f C)(st f D)(st f AA)(st f BB)(st f CC)(st f DD).
Proof. unfold rows,erases;cbn [subst_formula];rewrite !fact_subst,!witness_sub;reflexivity. Qed.
Lemma fields_ren V H I P J Q n A B C D f:
 rename_formula f(fields V H I P J Q n A B C D)=
 fields(rn f V)(rn f H)(rn f I)(rn f P)(rn f J)(rn f Q)(rn f n)(rn f A)(rn f B)(rn f C)(rn f D).
Proof. unfold fields;rewrite ArithmeticBoundedClauseSyntax.block_rename;unfold rows;
 cbn [rename_formula];rewrite !erases_ren,!witness_ren;cbn [rn];rewrite !ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma pack G V H I P J Q n A B C D AA BB CC DD
 (ra:derives G(erases V H n A AA))(rc:derives G(erases V H n C CC))
 (rb:derives G(erases V H(Succ n)B BB))(rd:derives G(erases V H(Succ n)D DD))
 (eqA:derives G(witness I P n AA CC))(eqB:derives G(witness J Q(Succ n)BB DD)):
 derives G(fields V H I P J Q n A B C D).
Proof.
 pose(a:=fun i=>nth i[DD;CC;BB;AA]Zero).
 unfold fields;rewrite <-(tail_formula 4 a (block 4 _ _));apply ArithmeticBoundedBlockSubstitution.introduce.
 - intros i h;rewrite assign_before,tail_term by exact h.
   destruct i as [|[|[|[|i]]]];try lia;apply ArithmeticDiscreteOrder.reflects;
   first[exact(field_bound _ _ _ _ _ 2 rd)|exact(field_bound _ _ _ _ _ 2 rc)|
         exact(field_bound _ _ _ _ _ 2 rb)|exact(field_bound _ _ _ _ _ 2 ra)].
 - rewrite rows_sub,!assign_up;unfold rows;repeat first[assumption|apply and_intro].
Qed.
Lemma bounded_fields V H I P J Q n A B C D:bounded(fields V H I P J Q n A B C D).
Proof. apply ArithmeticBoundedQuantifierBlocks.exists_bounded;unfold rows,erases,witness,row;repeat first[apply fact_bounded|apply bounded_and|apply bounded_ex]. Qed.
Print Assumptions pack.

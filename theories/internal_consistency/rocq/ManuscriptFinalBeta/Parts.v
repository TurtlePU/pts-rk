(** Project both erased beta inputs from the single Code row of the
    redex. The continuation receives the actual child rows in that table. *)
From Stdlib Require Import List.
From ManuscriptSourceSix Require SignedRows.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews ErasureFunctionViews.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticDomainSyntax ArithmeticSourceStageSelection.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ErasureFunctionViews.
Local Abbreviation rn:=rename_term.
Local Abbreviation red:=SignedRows.redex.
Local Abbreviation lam:=(binary TLam).

Lemma lambda G V H W R n A t l Z (joint:derives G(TypingProgram.model V R(Succ W)H))
 (parent:derives G(erases V H n(lam A t)l))
 (use:forall J f,mv G J f->forall s,derives J(erases(rn f V)(rn f H)(Succ(rn f n))(rn f t)s)->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(inspect_shape G V R(Succ W)H n elam(SignedRows.regs[Zero;A;t])l Z joint parent).
 intros J f a m D shape _ [C _]. apply(use J f m(a 4)).
 eapply transport_input;[exact(ArithmeticEquality.successor _ _ _ D)|exact(ArithmeticBinaryConstructors.binary_second _ TLam _ _ _ _ shape)|exact(C 1 _ _ eq_refl)].
Qed.
Theorem redex G V H W R n A t u l Z (joint:derives G(TypingProgram.model V R(Succ W)H))
 (parent:derives G(erases V H n(red A t u)l))
 (use:forall J f,mv G J f->forall s w,derives J(erases(rn f V)(rn f H)(Succ(rn f n))(rn f t)s)->
   derives J(erases(rn f V)(rn f H)(rn f n)(rn f u)w)->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(inspect_shape G V R(Succ W)H n eapp(SignedRows.regs[Zero;lam A t;u])l Z joint parent).
 intros J f a m D shape _ [C _].
 pose proof(m _ joint)as M;rewrite TypingViews.model_ren in M.
 pose(fn:=transport_input _ _ _ _ _ _ _ _ D (ArithmeticBinaryConstructors.binary_first _ TApp _ _ _ _ shape)(C 0 _ _ eq_refl)).
 clearbody fn. change(derives J(erases(rn f V)(rn f H)(rn f n)(rn f(lam A t))(a 3)))in fn;rewrite ArithmeticBinaryConstructors.binary_rename in fn.
 pose(arg:=transport_input _ _ _ _ _ _ _ _ D (ArithmeticBinaryConstructors.binary_second _ TApp _ _ _ _ shape)(C 1 _ _ eq_refl)).
 clearbody arg. change(derives J(erases(rn f V)(rn f H)(rn f n)(rn f u)(a 4)))in arg.
 eapply(lambda _ _ _ _ _ _ _ _ _ _ M fn);intros K g more s body.
 pose proof(more _ arg)as operand;rewrite erases_ren in operand.
 rewrite ArithmeticDomainSyntax.rename_formula_comp;apply(use K (fun i=>g(f i))(ArithmeticSourceStageSelection.compose _ _ _ _ _ m more)s(rn g(a 4))).
 - rewrite !ArithmeticEquality.rename_term_comp in body;exact body.
 - cbn [full acted SignedRows.regs nth] in operand;rewrite !ArithmeticEquality.rename_term_comp in operand;exact operand.
Qed.
Print Assumptions redex.

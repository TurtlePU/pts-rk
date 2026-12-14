(** Construct both zero shifts needed by the output erase_pi row. Their
    sources are obtained from scope preservation for the child substitutions. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions ArithmeticSubstitutionScope
 ArithmeticScopeCarrier ArithmeticShiftEnvelopes ArithmeticEquality ArithmeticModelCarrier ArithmeticContextInsertionSyntax ArithmeticDomainSyntax ArithmeticBinaryConstructors ArithmeticSourceStageSelection.
From ManuscriptArithmeticEquations Require AgreementScope.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews.
From ManuscriptErasureScope Require Templates.
From ManuscriptErasureSubstitute Require Import RawWrites Links.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.

Definition family_scope G V P D n b
 (raw:derives G(model V P(Succ V)))(room:derives G(Le(Workspace.price D)V))
 (digits:derives G(Le(AgreementScope.scope_width 5)V))(depth:derives G(Le n D))(small:derives G(Le b D))
 (body:derives G(scoped V P(Succ n)b)):derives G(scoped V P n(lam dummy b)).
Proof.
 pose(p:=fun j=>nth j[n;b]Zero).
 assert(regs:Workspace.small G p D)by(intros [|[|j]];cbn[p nth];[exact depth|exact small|destruct j;apply zero]).
 apply(Templates.sc_lam G V P D p raw regs room(Var 0)dummy(Var 1));[vm_compute;lia| |exact body].
 apply(Templates.sc_leaf G V P D p raw regs room(Var 0)false(nc 2)(Succ(Succ Zero)));[vm_compute;lia|
 exact(AgreementScope.natural_row G 5 V P raw digits 2 ltac:(vm_compute;lia))|apply eq_reflexivity].
Qed.

Definition scopes G B T V P n k w v a b a' b'
 (base:derives G(model B T(Succ B)))(dest:derives G(model V P(Succ V)))
 (grow:derives G(Le(ArithmeticScopeCarrier.scope_limit B)V))(price:derives G(Le(Workspace.price B)V))
 (digits:derives G(Le(AgreementScope.scope_width 5)V))(cut:derives G(Le k n))(depth:derives G(Le n B))
 (arg:derives G(scoped V P n w))(carry:derives G(scoped V P(Succ n)v))
 (sa:derives G(scoped B T(Succ n)a))(sb:derives G(scoped B T(Succ(Succ n))b))
 (left:derives G(sub B T k w a a'))(right:derives G(sub B T(Succ k)v b b')):
 derives G(And(scoped V P n a')(scoped V P n(lam dummy b'))).
Proof.
 pose(l:=ArithmeticSubstitutionScope.scope_substitute G B V T P n k w a a' grow base dest cut sa arg left).
 pose(r:=ArithmeticSubstitutionScope.scope_substitute G B V T P (Succ n)(Succ k)v b b' grow base dest
   (ArithmeticSuccessorDeductions.successor_monotone _ _ _ cut)sb carry right).
 apply and_intro;[exact l|refine(family_scope _ _ _ _ _ _ dest price digits depth _ r)].
 Unshelve. exact(ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ _ _ 3 right)).
Qed.

Definition pair G V P Z S n a b F (source:derives G(model V P(Succ V)))(dest:derives G(model Z S(Succ Z)))
 (room:derives G(Le(ArithmeticShiftEnvelopes.limit V)Z))(scope:derives G(And(scoped V P n a)(scoped V P n(lam dummy b))))
 (go:forall J f x y,moves G J f -> derives J(shifted(rn f Z)(rn f S)(rn f a)x) ->
    derives J(shifted(rn f Z)(rn f S)(lam dummy(rn f b))y) -> derives J(rename_formula f F)):derives G F.
Proof.
 eapply(Links.zero_shift _ _ _ _ _ _ _ _ source dest room(and_left _ _ _ scope));intros J f x mv first.
 pose proof(mv _ source)as m;pose proof(mv _ dest)as d;rewrite model_rename in m,d.
 pose proof(mv _ room)as cost;cbn[rename_formula]in cost;rewrite ArithmeticShiftEnvelopes.limit_rename in cost.
 pose proof(mv _ (and_right _ _ _ scope))as s;unfold scoped,original in s;rewrite fact_rename in s;cbn [List.map]in s.
 eapply(Links.zero_shift _ _ _ _ _ _ _ _ m d cost s);intros I g y mg second.
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof(mg _ first)as l;unfold shifted,original in l,second|-*;rewrite fact_rename in l;cbn[List.map rename_term]in l,second.
 rewrite !ArithmeticEquality.rename_term_comp in l,second.
 unfold TypingProgram.lam in second;rewrite ArithmeticBinaryConstructors.binary_rename in second.
 apply(go I (fun j=>g(f j))(rn g x)y(ArithmeticSourceStageSelection.compose _ _ _ _ _ mv mg)l second).
Qed.
Print Assumptions scopes.
Print Assumptions pair.

(** Synchronized old/new positions of one guarded copy. Each position
    records the four root coordinates and its address in the original
    raw term. A child step follows the same side of matching actual
    constructors and their label trees, incrementing the binder cutoff
    on entry into a product or lambda body. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallBounds ArithmeticStructuralCallBounds
 ArithmeticBinaryConstructors ArithmeticRankedRedexProgram ArithmeticHornProofs ArithmeticClauseFormula ArithmeticClauseInvariant ArithmeticHornInstanceSyntax ArithmeticLocalAssignments
 ArithmeticPositiveActions ArithmeticPositiveClosureSyntax ArithmeticFiniteSetActions ArithmeticFiniteComprehension ArithmeticFiniteLeastRelation ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions
 ArithmeticRelativeHornConstruction ArithmeticHornModelSubstitution ArithmeticLeastModelSubstitution ArithmeticFusedOccurrenceCopyAddress.
Module ArithmeticFusedOccurrenceCopyPosition.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticPositiveClosureSyntax.ArithmeticPositiveClosureSyntax
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornConstruction.ArithmeticRelativeHornConstruction
 ArithmeticHornProofs.ArithmeticHornProofs ArithmeticClauseInvariant.ArithmeticClauseInvariant ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp. Local Abbreviation mark:=ArithmeticRankedRedexProgram.app_stamp.
Local Abbreviation mode:=ArithmeticBinaryConstructors.mode. Local Abbreviation tag:=ArithmeticBinaryConstructors.tag. Local Abbreviation next:=ArithmeticBinaryConstructors.next.
Local Abbreviation first:=ArithmeticFusedOccurrenceCopyAddress.first. Local Abbreviation second:=ArithmeticFusedOccurrenceCopyAddress.second.
Definition args (t l u b a k x e y c:term):=[t;l;u;b;a;k;x;e;y;c].
Definition key t l u b a k x e y c:=invoke Context(args t l u b a k x e y c).
Definition at0 Z V t l u b a k x e y c:=ArithmeticCheckerFacts.fact Z(Succ V)Context(args t l u b a k x e y c).
Definition size B:=key B B B B B B B B B B.
Inductive edge:=Root|Child (kind:mode)(right:bool).
Definition label(q:mode) g i a b:=match q with ArithmeticBinaryConstructors.AppNode=>mark g a b|_=>bind g i a b end.
Definition parent q(s:fs):=key(s 0)(s 1)(s 2)(s 3)(s 4)(s 5)(binary(tag q)(s 6)(s 7))(label q(s 10)(s 11)(s 8)(s 9))
 (binary(tag q)(s 12)(s 13))(label q(s 16)(s 17)(s 14)(s 15)).
Definition previous q(s:fs):=match q with Root=>[]|Child m _=>[parent m s]end.
Definition result q(s:fs):=let atp:=key(s 0)(s 1)(s 2)(s 3)in match q with
 |Root=>atp Zero Zero(s 0)(s 1)(s 2)(s 3)
 |Child m false=>atp(first(s 4))(s 5)(s 6)(s 8)(s 12)(s 14)
 |Child m true=>atp(second(s 4)(s 6))(next m(s 5))(s 7)(s 9)(s 13)(s 15)end.
Definition rule q:=Rule {|head:=result q Var;premises:=previous q Var;guards:=[]|}(match q with Root=>0|_=>1 end).
Definition program:=map rule[Root;Child ArithmeticBinaryConstructors.PiNode false;Child ArithmeticBinaryConstructors.PiNode true;
 Child ArithmeticBinaryConstructors.LamNode false;Child ArithmeticBinaryConstructors.LamNode true;Child ArithmeticBinaryConstructors.AppNode false;Child ArithmeticBinaryConstructors.AppNode true].
Definition index q:=match q with Root=>0|Child ArithmeticBinaryConstructors.PiNode false=>1|Child ArithmeticBinaryConstructors.PiNode true=>2|
 Child ArithmeticBinaryConstructors.LamNode false=>3|Child ArithmeticBinaryConstructors.LamNode true=>4|Child ArithmeticBinaryConstructors.AppNode false=>5|Child ArithmeticBinaryConstructors.AppNode true=>6 end.
Definition arity q:=local_count(body(rule q)).
Definition model V Z:=least(operator program(shift_term V)(shift_term Zero)(shift_term Zero))Z(Succ V).
Definition addressed Z V t l u b a k x e y c:=And(at0 Z V t l u b a k x e y c)(ArithmeticFusedOccurrenceCopyAddress.span t a x).
Lemma at_ren Z V t l u b a k x e y c f:rename_formula f(at0 Z V t l u b a k x e y c)=at0(rn f Z)(rn f V)(rn f t)(rn f l)(rn f u)(rn f b)(rn f a)(rn f k)(rn f x)(rn f e)(rn f y)(rn f c).
Proof. unfold at0;rewrite ArithmeticCheckerFacts.fact_rename;reflexivity. Qed.
Lemma at_sub Z V t l u b a k x e y c f:subst_formula f(at0 Z V t l u b a k x e y c)=at0(st f Z)(st f V)(st f t)(st f l)(st f u)(st f b)(st f a)(st f k)(st f x)(st f e)(st f y)(st f c).
Proof. unfold at0;rewrite ArithmeticCheckerFacts.fact_subst;reflexivity. Qed.
Lemma model_ren V Z f:rename_formula f(model V Z)=model(rn f V)(rn f Z).
Proof. unfold model;rewrite least_rename,(operator_rename program V Zero Zero f);reflexivity. Qed.
Lemma model_sub V Z f:subst_formula f(model V Z)=model(st f V)(st f Z).
Proof. unfold model;rewrite ArithmeticLeastModelSubstitution.least_subst,(ArithmeticHornModelSubstitution.relative_operator_subst program V Zero Zero f);reflexivity. Qed.
Theorem fresh G V:derives G(BEx(ArithmeticFiniteSetActions.capacity(Succ V))(model(shift_term V)(Var 0))).
Proof. pose proof(ArithmeticFiniteLeastRelation.construct_least G(operator program(shift_term V)(shift_term Zero)(shift_term Zero))(Succ V)(operator_bounded _ _ _ _))as H.
 unfold ArithmeticPositiveActions.insert in H;rewrite(operator_rename program V Zero Zero S)in H;exact H. Qed.
Definition before G Z V q(s:fs):Type:=match q with Root=>unit|Child m _=>derives G(at0 Z V(s 0)(s 1)(s 2)(s 3)(s 4)(s 5)
 (binary(tag m)(s 6)(s 7))(label m(s 10)(s 11)(s 8)(s 9))(binary(tag m)(s 12)(s 13))(label m(s 16)(s 17)(s 14)(s 15)))end.
Definition install G V Z q (s:fs) (M:derives G(model V Z))(room:forall h,h<arity q->derives G(Le(s h)V))
 (B:derives G(Le(result q s)V))(P:before G Z V q s):derives G(And(Le(Succ(result q s))(Succ V))(ArithmeticFiniteComprehension.member Z(result q s))).
Proof.
 eapply(instance G program(rule q)(index q)V Zero Zero Z(Succ V)s(result q s));
 [destruct q as [|[][]];reflexivity|exact M|exact room|destruct q as [|[][]];apply eq_reflexivity|destruct q as [|[][]];apply eq_reflexivity| |destruct q as [|[][]];apply eq_reflexivity|apply ArithmeticSuccessorDeductions.successor_monotone;exact B].
 destruct q as [|m side];[apply eq_reflexivity|].
 destruct m,side;match type of P with before _ _ _ (Child ?m _) _=>change(derives G(And(inst(parent m s)(predicate Z(Succ V)))(Eq Zero Zero)))end;
 rewrite predicate_inst;apply and_intro;[exact P|apply eq_reflexivity|exact P|apply eq_reflexivity|exact P|apply eq_reflexivity|exact P|apply eq_reflexivity|exact P|apply eq_reflexivity|exact P|apply eq_reflexivity].
Qed.
End ArithmeticFusedOccurrenceCopyPosition.
Print Assumptions ArithmeticFusedOccurrenceCopyPosition.fresh.
Print Assumptions ArithmeticFusedOccurrenceCopyPosition.install.

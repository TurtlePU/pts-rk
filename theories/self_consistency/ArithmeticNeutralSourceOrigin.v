(** Select the product hidden in the actual beta body's application typing.
    Typing functionality identifies the resulting sort with the original
    codomain grade, before any destination computation. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticFactTransport
 ArithmeticNormalizedApplicationOrigin ArithmeticSourceBetaLeafCases ArithmeticSourceBetaApplicationParts ArithmeticSourceBetaCommonRoom ArithmeticTypedSourceImages ArithmeticTypedSourceImageBinders
 ArithmeticSourceBinderTrip ArithmeticTypedSourceBetaFrame ArithmeticSourceLocations ArithmeticSourceModelWitnesses ArithmeticTypingFunctionality ArithmeticBinaryConstructors ArithmeticArgumentPruning.
Module ArithmeticNeutralSourceOrigin.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSourceLocations.ArithmeticSourceLocations.
Local Abbreviation obs:=ArithmeticSourceBetaLeafCases.observations.
Local Abbreviation rn:=rename_term.
Local Abbreviation ren:=rename_parameters.
Local Abbreviation app:=(binary TApp).
Local Abbreviation xt:=(binary GExtend).
Local Abbreviation srt:=(unary TSort).
Local Abbreviation typ:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation nrm:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation parts:=ArithmeticNormalizedApplicationOrigin.parts.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let a:=constr:(and_right _ _ _ H) in get a].
Theorem original G e a b c r d i k w p wa wc wt wx v q j h u z f x X (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z) (E:derives G (Eq (wt 7)(app f x)))
 (go:forall J g A B ca av cb bv s dc du,ext G J g->
 derives J (parts (at_model (moved g w))(Succ(rn g(p 2)))(xt (rn g (p 3))(rn g (wa 7)))(rn g f)(rn g x)(rn g(wc 7)) A B ca av cb bv s dc du)->
 derives J (Eq cb (rn g (p 13)))->derives J (rename_formula g X)):derives G X.
Proof.
 destruct O as [[tr o bg rr da dc dt dx] guard L F H K];pose proof (ArithmeticSourceBinderTrip.body_paid tr) as paid.
 pose (P:=at_model w);assert (M:derives G (conditions P)) by (eapply and_left;do 2 eapply and_right;do 2 eapply and_left;exact paid).
 pose proof (ArithmeticTypedSourceBetaFrame.at_sort G P (Succ (p 2))(xt (p 3)(wa 7))(p 7)(p 13) wc M dc) as ic.
 pose proof (ArithmeticTypedSourceImageBinders.body_at_classifier _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M dt ic) as bt.
 assert (tc:derives G (typ P (Succ(p 2))(xt(p 3)(wa 7))(wc 7)(srt(p 13)))) by (eapply ArithmeticTypedSourceImages.typed;exact ic).
 assert (tf:derives G (typ P (Succ(p 2))(xt(p 3)(wa 7))(app f x)(wc 7))).
 { eapply ArithmeticFactTransport.transport;[|eapply ArithmeticTypedSourceImages.typed;exact bt];repeat first [split|exact E|apply eq_reflexivity|exact tt]. }
 assert (n:derives G (nrm P (Succ(p 2))(wt 7))) by (eapply ArithmeticTypedSourceImages.normal_value;eapply ArithmeticTypedSourceImages.subject;exact dt).
 pose proof (ArithmeticSourceBetaApplicationParts.children _ _ _ _ _ _ M n E) as ns.
 eapply (ArithmeticNormalizedApplicationOrigin.observe G P (Succ(p 2))(xt(p 3)(wa 7)) f x (wc 7));[exact M|exact tf|get ns|].
 intros J g A B ca av cb bv s dc0 du mv inputs;pose proof (mv _ tc) as t;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename in t.
 pose proof (mv _ M) as m;rewrite conditions_rename in m.
 eapply (go J g A B ca av cb bv s dc0 du mv);[unfold P in inputs;rewrite at_model_rename,ArithmeticBinaryConstructors.binary_rename in inputs;exact inputs|].
 eapply (ArithmeticTypingFunctionality.grade_unique J _ _ _ _ (rn g (Succ(p 2)))(rn g (xt(p 3)(wa 7)))(rn g (wc 7)) cb (rn g (p 13)) (original_model _ _ m)(normal_model _ _ m));[get inputs|exact t].
Qed.
End ArithmeticNeutralSourceOrigin.
Print Assumptions ArithmeticNeutralSourceOrigin.original.

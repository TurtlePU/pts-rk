(** The arithmetic room for another actual binder follows from the
    joint source-and-target syntax measure carried by the traversal. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTermTowerBounds ArithmeticCallBounds ArithmeticBinderContextRoom ArithmeticFusedSpineLength
 ArithmeticProjectedContextDescent ArithmeticBinaryConstructors ArithmeticProjectedBinderBudget ArithmeticProjectedBinderOffsets ArithmeticProjectedBinderWeakening
 ArithmeticHereditaryNormalSetup ArithmeticTypingOffsetParameters ArithmeticSourceModelWitnesses ArithmeticParallelPassBounds ArithmeticTypingOffsetOrigin.
Module ArithmeticProjectedBinderStep.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTermTowerBounds.ArithmeticTermTowerBounds
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation rn:=rename_term.
Local Abbreviation ren:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation raw:=ArithmeticParallelPassBounds.raw.
Local Abbreviation srt:=(unary TSort).
Local Abbreviation extend:=(binary GExtend).
Local Abbreviation dst F:=(HereditaryNormalParameters (out_bound F)(out_aux_bound F) Zero Zero (out_original F)(out_aux F) Zero Zero).
Local Abbreviation focus:=ArithmeticBinderContextRoom.focus.
Local Abbreviation state:=ArithmeticFusedSpineLength.state.
Local Abbreviation alloc:=ArithmeticProjectedBinderBudget.allocation.
Local Abbreviation data:=ArithmeticProjectedBinderBudget.data.
Local Abbreviation depth:=ArithmeticProjectedBinderBudget.depth.
Local Abbreviation typed:=ArithmeticProjectedBinderWeakening.typed.
Local Abbreviation orig:=ArithmeticProjectedBinderOffsets.origin.
Local Abbreviation value:=ArithmeticProjectedBinderOffsets.value.
Local Abbreviation judgments:=ArithmeticProjectedBinderOffsets.judgments.
Local Abbreviation shift0:=ArithmeticTypingOffsetOrigin.shifted.
Local Abbreviation fact0 P op xs:=(fact (syntax_table P)(Succ(syntax_bound P)) op xs).
Local Opaque iterate.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let t:=constr:(and_right _ _ _ H) in get t].
Definition room G v n root j parent child C E A U (N:derives G (Le n v)) (R:derives G (Le root (iterate 305 v)))
 (P:derives G (state v root j parent C E)) (B:derives G (Le U parent))
 (S:derives G (state v root (Succ j) child (extend C A)(extend E U))):
 derives G (And (Le (Succ j)(depth v))(And (Le (extend E U)(depth v))(And (Le (Add n j)(data v))(Le U (data v))))).
Proof.
 pose proof (ArithmeticFusedSpineLength.values _ _ _ _ _ _ _ P) as prior;pose proof (ArithmeticFusedSpineLength.values _ _ _ _ _ _ _ S) as next.
 assert (D0:derives G (Le (Succ j) root)) by (get next).
 assert (C0:derives G (Le (extend E U) (ArithmeticFusedSpineLength.limit v root))) by (get next).
 assert (de:derives G (Le j (iterate 305 v))) by (eapply transitive;[get prior|exact R]).
 apply and_intro;[eapply transitive;[exact D0|eapply transitive;[exact R|apply height_monotone;lia]]|apply and_intro].
 - eapply transitive;[exact C0|exact (ArithmeticBinderContextRoom.price _ v root (iterate 305 v) (increasing _ _ _) R)].
 - apply and_intro.
   + exact (sum_bound _ n j (iterate 305 v) (transitive _ _ _ _ N (increasing _ _ _)) de).
   + eapply transitive;[exact B|];eapply transitive;[get prior|];eapply transitive;[exact R|apply height_monotone;lia].
Qed.
Theorem binder G P n D x A d E u V g gv v R C B c cv y X root parent child source
 (M:derives G (alloc P v)) (H:derives G (orig P n D x A g gv)) (S:derives G (value P n D x A d E u V))
 (N:derives G (Le n v)) (RI:derives G (Le root (iterate 305 v)))
 (parent_state:derives G (state v root d parent C E)) (code:derives G (Le B parent))
 (child_state:derives G (state v root (Succ d) child (extend C source)(extend E B)))
 (TG:derives G (typed (dst P) (Add n d) E B (srt c))) (NG:derives G (fact0 (dst P) Natural [c;cv]))
 (MR:derives G (model (raw v) R (Succ(raw v)))) (Y:derives G (fact R (Succ(raw v)) Shift [Zero;u;y]))
 (use:forall J f Z,ext G J f->derives J (shift0 (ren f P) Zero (rn f V) Z)->
 derives J (value (ren f P)(rn f n)(rn f D)(rn f x)(rn f A)(Succ (rn f d))(extend (rn f E)(rn f B))(rn f y) Z)->
 derives J (judgments (ren f P)(Add (rn f n)(Succ (rn f d)))(extend (rn f E)(rn f B))(rn f y) Z (rn f g))->derives J (rename_formula f X)):derives G X.
Proof.
 pose proof (room G v n root d parent child C E source B N RI parent_state code child_state) as b.
 eapply (ArithmeticProjectedBinderOffsets.advance _ P n D x A d E u V g gv (raw v) R (data v) B c cv y);
 [eapply and_left;exact M|exact H|exact S|eapply ArithmeticProjectedBinderBudget.local;[exact M|get b|get b|get b|get b|exact TG|exact NG]|exact MR|exact Y|exact use].
Qed.
End ArithmeticProjectedBinderStep.
Print Assumptions ArithmeticProjectedBinderStep.binder.

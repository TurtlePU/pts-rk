(** An actual child typing bounds the original context after a binder.
    This funds offset weakening without comparing a hidden classifier
    with its enclosing subject. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTermTowerBounds ArithmeticSourceContextBudget ArithmeticTypedEnvironmentSyntax ArithmeticCallBounds
 ArithmeticFusedSpineLength ArithmeticEnvironmentCodeBudget ArithmeticBinaryConstructors
 ArithmeticProjectedBinderBudget ArithmeticProjectedBinderOffsets ArithmeticProjectedBinderWeakening
 ArithmeticHereditaryNormalSetup ArithmeticTypingOffsetParameters ArithmeticSourceModelWitnesses ArithmeticParallelPassBounds ArithmeticTypingOffsetOrigin.
Module ArithmeticSourceContextBinder.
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
Local Abbreviation state:=ArithmeticSourceContextBudget.state.
Local Abbreviation alloc:=ArithmeticProjectedBinderBudget.allocation.
Local Abbreviation data:=ArithmeticProjectedBinderBudget.data.
Local Abbreviation depth:=ArithmeticProjectedBinderBudget.depth.
Local Abbreviation typed:=ArithmeticProjectedBinderWeakening.typed.
Local Abbreviation typing:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation orig:=ArithmeticProjectedBinderOffsets.origin.
Local Abbreviation value:=ArithmeticProjectedBinderOffsets.value.
Local Abbreviation judgments:=ArithmeticProjectedBinderOffsets.judgments.
Local Abbreviation shift0:=ArithmeticTypingOffsetOrigin.shifted.
Local Abbreviation fact0 P op xs:=(fact (syntax_table P)(Succ(syntax_bound P)) op xs).
Local Opaque iterate.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let t:=constr:(and_right _ _ _ H) in get t].

Lemma state_rename v j C E f:rename_formula f (state v j C E)=state (rn f v)(rn f j)(rn f C)(rn f E).
Proof.
 unfold ArithmeticSourceContextBudget.state;cbn [rename_formula rename_term];f_equal.
Qed.

Theorem room G Q v n j C E A U m t T
 (N:derives G (Le n v)) (Bound:derives G (Le (normal_bound Q) v))
 (S:derives G (state v j C E)) (Code:derives G (Le U (iterate 301 v)))
 (Child:derives G (typing Q m (extend C A) t T)):
 derives G (And (state v (Succ j)(extend C A)(extend E U))
 (And (Le (Succ j)(depth v))(And (Le (extend E U)(depth v))(And (Le (Add n j)(data v))(Le U (data v)))))).
Proof.
 pose proof (ArithmeticSourceContextBudget.enter G v j C E A U S Code) as next.
 assert (J:derives G (Le (Succ j) v)) by
   (eapply transitive;[exact (ArithmeticSourceContextBudget.original _ _ _ _ _ _ _ _ _ next Child)|exact Bound]).
 apply and_intro;[exact next|apply and_intro;[eapply transitive;[exact J|apply increasing]|apply and_intro]].
 - eapply transitive;[exact (ArithmeticSourceContextBudget.context _ _ _ _ _ next J)|apply height_monotone;lia].
 - apply and_intro.
   + eapply transitive;[apply sum_bound;[exact N|apply ArithmeticCallBounds.forget_successor;exact J]|apply height_monotone;lia].
   + eapply transitive;[exact Code|apply height_monotone;lia].
Qed.

Theorem binder G P Q n D x A d E u V g gv v R C B c cv y X source m t T
 (M:derives G (alloc P v)) (H:derives G (orig P n D x A g gv)) (S:derives G (value P n D x A d E u V))
 (N:derives G (Le n v)) (Bound:derives G (Le (normal_bound Q) v))
 (Parent:derives G (state v d C E)) (Code:derives G (Le B (iterate 301 v)))
 (Child:derives G (typing Q m (extend C source) t T))
 (TG:derives G (typed (dst P) (Add n d) E B (srt c))) (NG:derives G (fact0 (dst P) Natural [c;cv]))
 (MR:derives G (model (raw v) R (Succ(raw v)))) (Y:derives G (fact R (Succ(raw v)) Shift [Zero;u;y]))
 (use:forall J f Z,ext G J f->derives J (state (rn f v)(Succ(rn f d))(extend(rn f C)(rn f source))(extend(rn f E)(rn f B)))->
 derives J (shift0 (ren f P) Zero (rn f V) Z)->
 derives J (value (ren f P)(rn f n)(rn f D)(rn f x)(rn f A)(Succ (rn f d))(extend (rn f E)(rn f B))(rn f y) Z)->
 derives J (judgments (ren f P)(Add (rn f n)(Succ (rn f d)))(extend (rn f E)(rn f B))(rn f y) Z (rn f g))->derives J (rename_formula f X)):derives G X.
Proof.
 pose proof (room G Q v n d C E source B m t T N Bound Parent Code Child) as b.
 eapply (ArithmeticProjectedBinderOffsets.advance _ P n D x A d E u V g gv (raw v) R (data v) B c cv y);
 [eapply and_left;exact M|exact H|exact S|eapply ArithmeticProjectedBinderBudget.local;[exact M|get b|get b|get b|get b|exact TG|exact NG]|exact MR|exact Y|].
 intros J f Z move sh val judge;eapply (use J f Z move);[|exact sh|exact val|exact judge].
 pose proof (move _ (and_left _ _ _ b)) as next.
 rewrite state_rename,!ArithmeticBinaryConstructors.binary_rename in next;exact next.
Qed.
End ArithmeticSourceContextBinder.
Print Assumptions ArithmeticSourceContextBinder.room.
Print Assumptions ArithmeticSourceContextBinder.binder.

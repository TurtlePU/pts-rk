(** A retained lambda observed after any finite sequence of actual moves
    still has its original domain grade. The readback's actual body and
    decoration carry a route from the original, typed lambda body. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFactTransport ArithmeticPairDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticRankedRedexProgram ArithmeticRankStampWitness ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticSelectedStampWitness ArithmeticLambdaGradeDecoration ArithmeticLiftedPassProgram ArithmeticLiftedPassConstructors ArithmeticLiftedPassStorage ArithmeticOccurrenceRoutes ArithmeticOccurrenceRouteLive ArithmeticOccurrenceRouteBudget ArithmeticOccurrenceRouteSteps ArithmeticOccurrenceCopyDescent ArithmeticSharedOccurrenceRoutes ArithmeticSharedApplicationReturn ArithmeticFirstApplicationReturn ArithmeticApplicationOccurrenceRoutes ArithmeticRetainedRouteSyntax ArithmeticRetainedRouteOperations ArithmeticRetainedRouteDescent ArithmeticUniformLambdaView ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticTypedRetainedRoute.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation rs:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation lam:=(binary TLam).
Local Abbreviation extend:=(binary GExtend).
Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp.
Local Abbreviation passbox:=ArithmeticLiftedPassStorage.fields.
Local Abbreviation tables:=ArithmeticLiftedPassConstructors.tables.
Local Abbreviation shared:=ArithmeticSharedApplicationReturn.shared.
Local Abbreviation carrier:=ArithmeticRankStampWitness.carrier.
Local Abbreviation live:=ArithmeticOccurrenceRouteLive.live.
Local Abbreviation seed:=ArithmeticRetainedRouteSyntax.seed.
Local Abbreviation marked:=ArithmeticLambdaGradeDecoration.marked.
Local Abbreviation typed:=ArithmeticLambdaGradeDecoration.typed.
Local Abbreviation part:=ArithmeticUniformLambdaView.parts.
Local Ltac get V:=first [exact V|exact (and_left _ _ _ V)|let t:=constr:(and_right _ _ _ V) in get t].
Definition state (p q:fs) z H n A t g i l r (a:nat):=match a with
 |8=>passbox p 2|9=>passbox p 3|10=>passbox p 4|11=>passbox p 5|12=>z|13=>H|14=>n|15=>A|16=>t|17=>g|18=>i|19=>l|20=>r|_=>q a end.
Definition replace_model G W R m C d Z W' Z' (E:derives G (Eq W W'))(F:derives G (Eq Z Z'))(M:derives G (ArithmeticLiftedPassProgram.model W R m C d Z)):derives G (ArithmeticLiftedPassProgram.model W' R m C d Z').
Proof.
 pose proof (eq_subst G W W' (ArithmeticLiftedPassProgram.model (Var 0)(shift_term R)(shift_term m)(shift_term C)(shift_term d)(shift_term Z)) E) as a;pose proof (eq_subst G Z Z' (ArithmeticLiftedPassProgram.model (shift_term W')(shift_term R)(shift_term m)(shift_term C)(shift_term d)(Var 0)) F) as b;unfold inst in a,b;rewrite !ArithmeticLiftedPassProgram.model_sub in a,b;cbn [subst_term replace_zero] in a,b;rewrite !instantiate_shift_term in a,b;exact (b (a M)).
Defined.
Definition initialize G X p q o z H n D A t g i j l h r v (S:derives G (shared p q o z (carrier(obs X)) H))(P:derives G (tables(passbox p)))(M:derives G (marked X n D A t g i j l h r v)):derives G (seed (state p q z H n A t g i l r)).
Proof.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ S))) as inc.
 apply and_intro;[get S|apply and_intro;[eapply replace_model;[apply symmetry;get S|apply symmetry;get S|exact P]|apply and_intro;[eapply and_left;eapply and_right;exact inc|apply and_intro]]].
 - eapply (ArithmeticApplicationOccurrenceRoutes.fields _ X _ _ D _ Zero _ h);[get S|get M].
 - eapply (ArithmeticApplicationOccurrenceRoutes.fields _ X _ _ (extend D A) _ j _ v);[get S|get M].
Defined.
Definition outcome X q z d word n D A t C i j l r v m B u b b' c0 E:=And (Eq i c0)(And (ArithmeticTypedEnvironmentSyntax.typing (obs X)(Succ n)(extend D A)t C)
 (And (payload X (Succ n)(extend D A)t j r v)(And (live q z d word n A l m B b)(live q z d E (Succ n)t r (Succ m)u b')))).
Theorem component G X p q o z H n D A t C g i j l h r v c ai bj d w m B u a g' b b' c0 R0 d0 aa ab h0 j0 Z
 (S:derives G (shared p q o z (carrier(obs X)) H))(P:derives G (tables(passbox p)))(M:derives G (marked X n D A t g i j l h r v))(T:derives G (typed X n D A t C c g ai i bj j))(D0:derives G (Le d H))(O:derives G (live q z d w n (lam A t)(bind g i l r) m (lam B u) a))
 (V:derives G (part R0 d0 m B u a g' b b' aa ab c0 h0 j0))
 (go:forall K f E,ext G K f->derives K (Eq (rn f g)(rn f g'))->derives K (outcome (ren f X)(rs f q)(rn f z)(rn f d)(rn f w)(rn f n)(rn f D)(rn f A)(rn f t)(rn f C)(rn f i)(rn f j)(rn f l)(rn f r)(rn f v)(rn f m)(rn f B)(rn f u)(rn f b)(rn f b')(rn f c0) E)->derives K (rename_formula f Z)):derives G Z.
Proof.
 pose (s:=state p q z H n A t g i l r).
 assert (out:derives G (ArithmeticRetainedRouteSyntax.output s d w m (lam B u) a)) by (eapply ArithmeticRetainedRouteDescent.project;[exact (initialize G X p q o z H n D A t g i j l h r v S P M)|exact D0|do 3 eapply and_right;exact O]).
 eapply (ArithmeticRetainedRouteSyntax.open_output G s d w m (lam B u) a Z out);intros K f y u' b1 b2 E mv children.
 pose proof (mv _ V) as vv;rewrite ArithmeticUniformLambdaView.parts_ren in vv.
 pose proof (mv _ M) as mm;unfold marked in mm;cbn [rename_formula] in mm;rewrite !payload_ren,!binary_rename in mm.
 pose proof (mv _ T) as tt;rewrite ArithmeticLambdaGradeDecoration.typed_ren in tt.
 pose proof (and_left _ _ _ children) as raw;rewrite binary_rename in raw.
 pose proof (transitivity _ _ _ _ (symmetry _ _ _ (and_left _ _ _ (and_right _ _ _ children)))(and_left _ _ _ vv)) as root.
 pose proof (ArithmeticPairDeductions.first _ _ _ _ _ root) as grades;pose proof (ArithmeticPairDeductions.second _ _ _ _ _ root) as labs.
 eapply (go K f E mv);[eapply ArithmeticPairDeductions.first;exact grades|apply and_intro;[eapply ArithmeticPairDeductions.second;exact grades|apply and_intro;[pose proof (and_right _ _ _ (and_right _ _ _ tt)) as orig;get orig|apply and_intro;[get mm|apply and_intro]]]].
 - eapply ArithmeticFirstApplicationReturn.current;[apply eq_reflexivity|apply symmetry;eapply binary_first;exact raw|eapply ArithmeticPairDeductions.first;exact labs|eapply and_left;do 2 eapply and_right;exact children].
 - eapply ArithmeticFirstApplicationReturn.current;[apply eq_reflexivity|apply symmetry;eapply binary_second;exact raw|eapply ArithmeticPairDeductions.second;exact labs|do 3 eapply and_right;exact children].
Qed.
End ArithmeticTypedRetainedRoute.
Print Assumptions ArithmeticTypedRetainedRoute.component.

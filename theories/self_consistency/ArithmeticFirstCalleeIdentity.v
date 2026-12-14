(** At the original application's real contracted variable call, the
    returned lambda and its complete decoration are the original argument. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticRankStampWitness ArithmeticHereditaryNormalSetup ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticRankedOccurrenceInduction ArithmeticOccurrenceRouteLive ArithmeticOccurrenceRoutes ArithmeticZeroWordRoute ArithmeticFirstSelectedCallee ArithmeticFirstApplicationRoutes ArithmeticFirstApplicationReturn ArithmeticTypedRetainedRoute ArithmeticSharedApplicationReturn ArithmeticApplicationOccurrenceReturn ArithmeticLiftedPassConstructors ArithmeticLiftedPassStorage ArithmeticOccurrenceVariableAction ArithmeticOccurrenceRouteSteps ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFirstCalleeIdentity.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation rs:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation var:=(unary TVar).
Local Abbreviation lam:=(binary TLam).
Local Abbreviation extend:=(binary GExtend).
Local Abbreviation observed:=ArithmeticFirstApplicationRoutes.received.
Local Abbreviation original:=ArithmeticFirstApplicationRoutes.original.
Local Abbreviation frame:=ArithmeticLiftedPassStorage.fields.
Local Abbreviation tables:=ArithmeticLiftedPassConstructors.tables.
Local Abbreviation observer:=ArithmeticSharedApplicationReturn.observers.
Local Abbreviation shared:=ArithmeticSharedApplicationReturn.shared.
Local Abbreviation carrier:=ArithmeticRankStampWitness.carrier.
Local Abbreviation seed:=ArithmeticZeroWordRoute.seed.
Local Abbreviation num:=ArithmeticOccurrenceVariableAction.num.
Local Abbreviation box:=ArithmeticOccurrenceRouteSteps.copy_tables.
Local Abbreviation returned:=ArithmeticApplicationOccurrenceReturn.returned.
Local Abbreviation word:=ArithmeticFirstApplicationRoutes.word.
Local Ltac get A:=first [exact A|exact (and_left _ _ _ A)|let B:=constr:(and_right _ _ _ A) in get B].
Definition state X (p q:fs) z H n t l g h (i:nat):=match i with
 |8=>frame p 2|9=>frame p 3|10=>frame p 4|11=>frame p 5|12=>z|13=>H|14=>n|15=>t|16=>l|17=>carrier(obs X)|18=>ranks X|19=>syntax_table(obs X)|20=>Succ(syntax_bound(obs X))|21=>g|22=>h|_=>q i end.
Definition initialize G X p q o z H n D t l g h (M:derives G (shared p q o z (carrier(obs X)) H))(T:derives G (tables(frame p)))(C:derives G (ArithmeticRankStampWitness.graph (obs X)(ranks X)))(E:derives G (payload X n D t g l h)):derives G (seed(state X p q z H n t l g h)).
Proof.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ M)))) as cmp.
 apply and_intro;[apply and_intro;[eapply ArithmeticTypedRetainedRoute.replace_model;[apply symmetry;get M|apply symmetry;get M|exact T]|eapply and_left;exact cmp]|apply and_intro;[exact C|get (and_left _ _ _ E)]].
Defined.
Theorem at_return G X p q obs0 z H (s r:fs) c arg l h V C a v y b u j i (ss rr:fs) L
 (I:derives G (observed X obs0 s (var c) arg r l h V C a v (observer p) q z H (frame p 0)(frame p 1) y b u j))
 (T:derives G (tables(frame p)))(M:derives G (ArithmeticSelectedStampLeaves.ready X))(F:derives G (Le(Succ i) H))
 (O:derives G (returned X q z i (word z s l)(Succ(s 0))(extend(s 1)(s 2))(var c) arg (s 7) r ss rr L)):
 derives G (And (num(box q)c Zero)(And (Eq(ss 1)(s 0))(And (Eq(lam(rr 2)(rr 3))(s 5))(Eq(rr 4) l)))).
Proof.
 pose (p0:=state X p q z H (s 0)(s 5) l (s 4) h).
 assert (S:derives G (shared p q (original s V C) z (carrier(obs X)) H)) by get I.
 pose proof (and_left _ _ _ (and_left _ _ _ I)) as src.
 assert (M0:derives G (seed p0)) by (eapply (initialize _ _ _ _ _ _ _ _ (s 1));[exact S|exact T|get M|get src]).
 assert (tb:derives G (ArithmeticOccurrenceRoutes.tables p0)) by (pose proof (and_left _ _ _ S) as funds;get funds).
 eapply (ArithmeticFirstSelectedCallee.at_return G X p q obs0 z H s r c arg l h V C a v y b u j i ss rr L _ I T F O).
 intros K f len mv nu limit path;apply and_intro.
 - change (derives K (rename_formula f (num(box q)c Zero)));unfold num;rewrite ArithmeticCheckerFacts.fact_rename;exact nu.
 - cbn [rename_formula];rewrite binary_rename.
 eapply (ArithmeticZeroWordRoute.stays K (rs f p0) len(rn f(ss 1))(lam(rn f(rr 2))(rn f(rr 3)))(rn f(rr 4))).
 + pose proof (mv _ tb) as t0;unfold ArithmeticOccurrenceRoutes.tables in t0;rewrite ArithmeticOccurrenceRoutes.model_ren in t0;exact t0.
 + exact (eq_rect _ (derives K) (mv _ M0) _ (ArithmeticRankedOccurrenceInduction.test_rename ArithmeticZeroWordRoute.setup p0 Zero Zero Zero Zero Zero Zero f)).
 + eapply transitive;[exact limit|exact (mv _ F)].
 + rewrite binary_rename in path;do 3 eapply and_right;exact path.
Qed.
End ArithmeticFirstCalleeIdentity.
Print Assumptions ArithmeticFirstCalleeIdentity.at_return.

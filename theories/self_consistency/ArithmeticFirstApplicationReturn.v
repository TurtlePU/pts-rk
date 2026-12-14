(** Match the actual first contractum to a subsequent computed beta site.
    Equality of its raw input and input label identifies both children and
    the old root grade, without assumptions naming any of these five fields. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFactTransport ArithmeticPairDeductions ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticRankedRedexProgram ArithmeticRankStampWitness ArithmeticSelectedStampWitness ArithmeticFirstApplicationRoutes ArithmeticApplicationOccurrenceReturn ArithmeticApplicationOccurrenceRoutes ArithmeticSharedApplicationReturn ArithmeticSharedOccurrenceRoutes ArithmeticOccurrenceRouteLive ArithmeticOccurrenceRoutes ArithmeticUniformSweepNodeFrame ArithmeticUniformSweepBetaSource ArithmeticUniformSweepBeta ArithmeticUniformSweepSite ArithmeticUniformSweepProvenance ArithmeticUniformContractumSupply ArithmeticLiftedPassStorage ArithmeticLiftedPassInvariant.
Module ArithmeticFirstApplicationReturn.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term).
Local Abbreviation app:=(binary TApp).
Local Abbreviation extend:=(binary GExtend).
Local Abbreviation mark:=ArithmeticRankedRedexProgram.app_stamp.
Local Abbreviation appnode:=ArithmeticRankedRedexProgram.Application.
Local Abbreviation live:=ArithmeticOccurrenceRouteLive.live.
Local Abbreviation observed:=ArithmeticFirstApplicationRoutes.received.
Local Abbreviation ret:=ArithmeticApplicationOccurrenceReturn.returned.
Local Abbreviation paired:=ArithmeticApplicationOccurrenceRoutes.paired.
Local Abbreviation source:=ArithmeticApplicationOccurrenceReturn.source.
Local Abbreviation at_site:=ArithmeticApplicationOccurrenceReturn.at_site.
Local Abbreviation passbox:=ArithmeticLiftedPassStorage.fields.
Local Abbreviation obsT:=ArithmeticSharedApplicationReturn.observers.
Local Abbreviation origin:=ArithmeticFirstApplicationRoutes.original.
Local Abbreviation word:=ArithmeticFirstApplicationRoutes.word.
Local Abbreviation call:=ArithmeticUniformSweepProvenance.call.
Local Abbreviation site:=ArithmeticUniformSweepSite.site.
Local Abbreviation frame:=ArithmeticUniformSweepBetaSource.frame.
Local Abbreviation post:=ArithmeticUniformSweepBeta.post.
Local Abbreviation cert:=ArithmeticUniformContractumSupply.certified.
Local Abbreviation worker:=ArithmeticUniformSweepBetaSource.worker.
Local Abbreviation edge:=ArithmeticUniformSweepProvenance.call_edges.
Local Abbreviation deco:=ArithmeticLiftedPassInvariant.decorate.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let q:=constr:(and_right _ _ _ H) in get q].
Definition current G p z i w n t l m u a m' u' a' (N:derives G (Eq m m'))(U:derives G (Eq u u'))(A:derives G (Eq a a'))(S:derives G (live p z i w n t l m u a)):derives G (live p z i w n t l m' u' a').
Proof.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ S))) as bounds.
 apply and_intro;[get S|apply and_intro;[get S|apply and_intro]].
 - apply and_intro;[eapply left_equality;[exact N|get bounds]|apply and_intro;eapply left_equality;[exact U|get bounds|exact A|get bounds]].
 - eapply ArithmeticFactTransport.transport;[|do 3 eapply and_right;exact S];repeat first [split|exact U|exact A|exact N|exact tt|apply eq_reflexivity].
Defined.
Definition align G X p z i w n D f x T r m y b u c s (I:derives G (at_site X p z i w n D f x T r m y b u c))
 (N:derives G (Eq m (s 1)))(Y:derives G (Eq (app y u)(app (s 2)(s 3))))(L:derives G (Eq (mark (r 5)b c)(mark (s 10)(s 4)(s 5)))):
 derives G (And (paired X p z i w n D f x T r (s 1)(s 2)(s 4)(s 3)(s 5))(source X p z i w n D f x T r (s 1)(app (s 2)(s 3))(mark (s 10)(s 4)(s 5)))).
Proof.
 pose proof (and_left _ _ _ I) as kids;pose proof (ArithmeticPairDeductions.second _ _ _ _ _ L) as stamps.
 apply and_intro;[apply and_intro;[get kids|apply and_intro;[eapply current;[exact N|eapply binary_first;exact Y|eapply ArithmeticPairDeductions.first;exact stamps|get kids]|eapply current;[exact N|eapply binary_second;exact Y|eapply ArithmeticPairDeductions.second;exact stamps|get kids]]]|eapply current;[exact N|exact Y|exact L|eapply and_right;exact I]].
Defined.
Theorem beta G X p q fp z H t s0 f x orig l h V C a v y b u c A d old s r P C0 a0 h0
 (I:derives G (observed X t s0 f x orig l h V C a v (obsT p) fp z H (passbox p 0)(passbox p 1) y b u c))
 (T:derives G (Le (Succ (Succ Zero)) H))(N:derives G (Eq (s0 0)(s 1)))(Y:derives G (Eq (s0 10)(app (s 2)(s 3))))(L:derives G (Eq a (mark (s 10)(s 4)(s 5))))
 (S:site G (deco A) p q d (appnode old) s (r 9))(D1:derives G (edge q old s r))(K:derives G (call (deco A) p d old s r))(F:frame G p old s d r P)(B:derives G (cert (worker p s r d) C0 a0 h0))(Z:derives G (post p s r d a0 h0)):
 derives G (ret X fp z (Succ Zero)(word z s0 l)(Succ(s0 0))(extend (s0 1)(s0 2)) f x (s0 7) orig s r a0).
Proof.
 eapply (ArithmeticSharedApplicationReturn.beta G X p q fp (origin s0 V C)(ArithmeticRankStampWitness.carrier(obs X)) z H _ _ _ _ _ _ _ _ A d old s r P C0 a0 h0);[get I|exact T| |exact S|exact D1|exact K|exact F|exact B|exact Z].
 eapply align;[get I|exact N|eapply transitivity;[apply symmetry;get I|exact Y]|eapply transitivity;[apply symmetry;get I|exact L]].
Qed.
End ArithmeticFirstApplicationReturn.
Print Assumptions ArithmeticFirstApplicationReturn.beta.

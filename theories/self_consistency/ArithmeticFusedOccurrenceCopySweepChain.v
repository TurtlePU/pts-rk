(** Composition of physical retained-lambda observations. At the common
    term and stamp the two domains agree by projection and the two body
    grades by functionality of the original rank observer. The joined
    reading fits the original bound independently of chain length. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticCallCongruence
 ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticPairDeductions ArithmeticRankedRedexCases ArithmeticRankedGradeFunctionality
 ArithmeticRankedRedexProgram ArithmeticUniformRankedNodes ArithmeticUniformStampObservers ArithmeticOccurrenceRouteAlternatives
 ArithmeticFusedOccurrenceCopySweepCode ArithmeticFusedZeroApplication ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopySweepChain.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction
 ArithmeticFusedOccurrenceCopySweepCode.ArithmeticFusedOccurrenceCopySweepCode.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation rk:=ArithmeticUniformStampObservers.rank_size.
Local Abbreviation models:=ArithmeticUniformStampObservers.models. Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation rank:=ArithmeticRankedRedexProgram.fact. Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let t:=constr:(and_right _ _ _ H) in get t].
Definition same_entry G p q n m t l i j v w s k r h (P:derives G(ArithmeticRankedRedexCases.model_at p))(Q:derives G(ArithmeticRankedRedexCases.model_at q))
 (L:derives G(side (p 0)(p 1)n t l i j s k))(R:derives G(side (q 0)(q 1)m t l v w r h)):
 derives G(And (Eq i v)(Eq j w)).
Proof.
 pose (raw:=transitivity _ _ _ _ (symmetry _ _ _ (and_left _ _ _ L))(and_left _ _ _ R)).
 pose (labels:=transitivity _ _ _ _ (symmetry _ _ _ (and_left _ _ _ (and_right _ _ _ L)))(and_left _ _ _ (and_right _ _ _ R))).
 pose (domain:=ArithmeticPairDeductions.second _ _ _ _ _ (ArithmeticPairDeductions.first _ _ _ _ _ labels)).
 pose (lb:=ArithmeticPairDeductions.second _ _ _ _ _ (ArithmeticPairDeductions.second _ _ _ _ _ labels)).
 pose (body:=ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ raw).
 apply and_intro;[exact domain|].
 eapply (ArithmeticRankedGradeFunctionality.unique G p q(s(5+k))(Succ n)(r(5+h))(Succ m)
 (s(1+k))(s(4+k))j(s(6+k))w(r(6+h)));[exact P|exact Q|get L|].
 eapply ArithmeticFactTransport.transport;[|do 2 eapply and_right;exact R].
 repeat first[split|exact tt|apply eq_reflexivity|apply symmetry;exact body|apply symmetry;exact lb].
Qed.
Definition same G p q n m t l i j v w s k r h (P:derives G(models p))(Q:derives G(models q))
 (L:derives G(side (rk p)(p 4)n t l i j s k))(R:derives G(side (rk q)(q 4)m t l v w r h)):
 derives G(And (Eq i v)(Eq j w)).
Proof. eapply (same_entry G (pars p)(pars q));[get P|get Q|exact L|exact R]. Qed.
Lemma side_ren V R n t l i j s k f:rename_formula f (side V R n t l i j s k)=
 side (rn f V)(rn f R)(rn f n)(rn f t)(rn f l)(rn f i)(rn f j)(ren f s) k.
Proof. unfold side,bind;cbn [rename_formula];rewrite ArithmeticBinaryConstructors.binary_rename,
 !ArithmeticCallSyntax.pair_rename,ArithmeticRankedRedexProgram.fact_rename;reflexivity. Qed.
Lemma packet_ren p n t l u a f:rename_formula f(packet p n t l u a)=packet(ren f p)(rn f n)(rn f t)(rn f l)(rn f u)(rn f a).
Proof. unfold packet;rewrite ArithmeticOccurrenceRouteAlternatives.branch_ren;reflexivity. Qed.
Definition repack G p n t l u a z c s r (M:derives G(models p))
 (Bs:forall k,k<16->derives G(Le(s k)(rk p)))(Br:forall k,k<16->derives G(Le(r k)(rk p)))
 (X:derives G(both(options p)t l n u a s))(Y:derives G(both(options p)u a n z c r)):
 derives G(packet p n t l z c).
Proof.
 pose (E:=same G p p n n u a (s 0)(s 1)(r 0)(r 1)s 9 r 2 M M (and_right _ _ _ X)(and_left _ _ _ Y)).
 pose (q:=fun k=>if Nat.ltb k 9 then s k else r k).
 assert (B:forall k,k<16->derives G(Le(q k)(rk p))) by (intros k K;unfold q;destruct (Nat.ltb k 9);[apply Bs|apply Br];exact K).
 assert (R:derives G (both (options p)t l n z c q)).
 { apply and_intro;[eapply and_left;exact X|].
   pose (last:=and_right _ _ _ Y);apply and_intro;[get last|apply and_intro].
   - eapply transitivity;[get last|];apply ArithmeticCallCongruence.pair_equal;[apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|apply symmetry;get E]|apply eq_reflexivity].
   - eapply ArithmeticFactTransport.transport;[|do 2 eapply and_right;exact last];repeat first[split|exact tt|apply eq_reflexivity|apply symmetry;get E]. }
 pose (result:=ArithmeticOccurrenceRouteAlternatives.pack language G true (options p)t l n z c q B R).
 eapply or_elim;[exact result|apply here|apply here].
Qed.
Theorem join G p n t l u a z c (M:derives G(models p))(L:derives G(keeps p n t l u a))(R:derives G(keeps p n u a z c)):
 derives G(keeps p n t l z c).
Proof.
 apply imp_intro.
 eapply (ArithmeticOccurrenceRouteAlternatives.open_branch language _ true (options p)t l n u a);
 [eapply imp_elim;[apply under;exact L|apply here]|].
 intros K f s mv Bs X;rewrite packet_ren.
 pose proof (mv _ (under _ _ _ M)) as P;rewrite ArithmeticUniformStampObservers.models_ren in P.
 pose proof (mv _ (under _ _ _ R)) as RR;rewrite keeps_ren in RR.
 change (derives K (both(options(ren f p))(rn f t)(rn f l)(rn f n)(rn f u)(rn f a)s)) in X.
 pose (middle:=and_left _ _ _ (and_right _ _ _ X)).
 pose (next:=imp_elim _ _ _ RR (ArithmeticFusedZeroApplication.lambda_at _ _ _ _ (symmetry _ _ _ middle))).
 eapply (ArithmeticOccurrenceRouteAlternatives.open_branch language _ true (options(ren f p))(rn f u)(rn f a)(rn f n)(rn f z)(rn f c));[exact next|].
 intros K' g r mv' Br Y;rewrite packet_ren.
 pose proof (mv' _ P) as MM;rewrite ArithmeticUniformStampObservers.models_ren in MM.
 pose proof (mv' _ X) as XX;unfold both in XX;cbn [rename_formula] in XX;rewrite !side_ren in XX.
 eapply (repack K' (ren g(ren f p)) _ _ _ _ _ _ _ (ren g s) r);[exact MM| |exact Br|exact XX|exact Y].
 intros k H;exact (mv' _ (Bs k H)).
Qed.
End ArithmeticFusedOccurrenceCopySweepChain.
Print Assumptions ArithmeticFusedOccurrenceCopySweepChain.join.

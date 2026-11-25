(** Update the product-exposure invariant at one literal adjacent pair of
    digits. A positive head path spends one count before its residual is stored. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticHeadPathProgram ArithmeticHeadPathFront ArithmeticHeadPathZero ArithmeticFactTransport
 ArithmeticFusedSymbolicRoundHeadStore ArithmeticFusedSymbolicRoundHeadAdvance ArithmeticFusedSymbolicRoundExposureSyntax ArithmeticTermTowerBounds
 ArithmeticRankedHistoryDescent ArithmeticParallelPassObservation ArithmeticProjectedRawInput ArithmeticGuardedHeadStorePath ArithmeticWeakTargetModelRecovery
 ArithmeticSourceModelWitnesses ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticLambdaWorkerProfile ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks
 ArithmeticClauseFormula ArithmeticCallBounds ArithmeticFormulaActions ArithmeticClauseRenaming ArithmeticInductionSyntax ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation.
Module ArithmeticFusedSymbolicRoundExposureStep.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticFusedSymbolicRoundExposureSyntax.ArithmeticFusedSymbolicRoundExposureSyntax.
Local Abbreviation rn:=rename_term. Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation pi:=(binary TPi). Local Abbreviation hp:=ArithmeticHeadPathProgram.fact.
Local Abbreviation digit:=ArithmeticRankedHistoryDescent.digit. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped. Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation obs:=ArithmeticParallelPassObservation.obs. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation single:=ArithmeticGuardedHeadStorePath.single.
Local Abbreviation mod:=ArithmeticFusedSymbolicRoundHeadStore.models. Local Abbreviation cap:=ArithmeticFusedSymbolicRoundHeadStore.capacity.
Definition found_at G p i n t k a b (hi:derives G (Le i(p 4)))(len:derives G (Le (p 4)(p 6)))(d:derives G (digit p i t))(eq:derives G (Eq t(pi a b)))
 (data:derives G (fields false p i n t k a b)):derives G (won p).
Proof.
 destruct (path_fields _ _ _ _ _ _ _ _ (and_right _ _ _ (and_right _ _ _ data))) as [[_ ba] bb].
 eapply (pack G true p Zero Zero Zero i a b (transitive _ _ _ _ hi len) ba bb).
 apply and_intro;[exact hi|apply and_intro;[eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact (and_left _ _ _ (and_right _ _ _ data))]|]].
 exact (ArithmeticLambdaWorkerProfile.digit_value _ _ _ _ _ _ eq d).
Defined.
Lemma choice_ren p i n t f:rename_formula f(choice p i n t)=choice (ren f p)(rn f i)(rn f n)(rn f t).
Proof. unfold choice,won;cbn [rename_formula];rewrite !packet_ren;reflexivity. Qed.
Definition end_live G p n t j a b (T:derives G (ArithmeticHeadPathProgram.model (p 6)(p 10)(Succ(p 6))(p 7)))(len:derives G (Le (p 4)(p 6)))
 (digit0:derives G (digit p Zero t))(f:derives G (fields false p Zero n t j a b)):derives G (won p).
Proof.
 pose (eq:=forward _ _ _ (arithmetic G _ (order_zero j))(and_left _ _ _ f)).
 assert (head0:derives G (hp (p 6)(p 7)n t Zero(pi a b))) by
 (eapply (ArithmeticFactTransport.transport _ _ _ Context [n;t;j;pi a b]);[repeat split;first [apply eq_reflexivity|exact eq]|exact (and_right _ _ _ (and_right _ _ _ f))]).
 exact (found_at _ _ _ _ _ _ _ _ (zero _ _) len digit0 (ArithmeticHeadPathZero.identity _ _ _ _ _ _ _ _ T head0) f).
Defined.
Definition finish G p n t (T:derives G (ArithmeticHeadPathProgram.model (p 6)(p 10)(Succ(p 6))(p 7)))(len:derives G (Le (p 4)(p 6)))
 (digit0:derives G (digit p Zero t))(h:derives G (choice p Zero n t)):derives G (won p).
Proof.
 eapply or_elim;[exact h|apply here|]. eapply (use _ false p Zero n t _ (here _ _));intros J f m k a b data.
 unfold won;rewrite packet_ren;pose proof (m _ (under _ _ _ T)) as mt;rewrite ArithmeticHeadPathProgram.model_rename in mt.
 pose proof (m _ (under _ _ _ digit0)) as d;unfold digit in d;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename in d.
 exact (end_live J (ren f p)(rn f n)(rn f t) k a b mt (m _ (under _ _ _ len)) d data).
Qed.
Definition payment G len bound i j k (cost:derives G (Le (Add len (Succ j))(Add bound (Succ i))))(small:derives G (Le k j)):
 derives G (Le (Add len k)(Add bound i)).
Proof.
 eapply transitive;[apply ArithmeticAdditionOrder.right_monotone;exact small|].
 apply ArithmeticDiscreteOrder.reflects;eapply right_equality;[apply arithmetic,addition_successor|].
 eapply left_equality;[apply arithmetic,addition_successor|exact cost].
Defined.
Definition positive (one:single) G p q i t y k a b j c u (M:derives G (mod(p 6)(p 9)(p 10)(p 7)))(mp:derives G (frame q))
 (cost:derives G (Le(cap(p 11))(p 6)))(dn:derives G (Le(p 2)(p 11)))(dy:derives G (Le y(p 11)))(len:derives G (Le(p 4)(p 11)))(hi:derives G (Le (Succ i)(p 4)))
 (sy:sc G (p 2)y)(o:derives G (obs q (p 2)t y))(data:derives G (fields false p (Succ i)(p 2)t k a b))
 (eq:derives G (Eq k(Succ j)))(tail:derives G (hp(p 6)(p 7)(p 2)u j(pi a b)))(w:derives G (ArithmeticWeakTargetModelRecovery.weak(p 6)(p 10)(p 2)t c u)):
 derives G (choice p i (p 2)y).
Proof.
 pose (short:=ArithmeticDiscreteOrder.reflects _ _ _ (left_equality _ _ _ _ eq (and_left _ _ _ data))).
 pose (dj:=transitive _ _ _ _ short (transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ hi)len)).
 pose (fund:=left_equality _ _ _ _ (addition _ _ _ _ _ (eq_reflexivity _ _) eq)(and_left _ _ _ (and_right _ _ _ data))).
 eapply (ArithmeticFusedSymbolicRoundHeadAdvance.advance one G q (p 6)(p 9)(p 10)(p 7)(p 11)(p 2)t c u j a b y _ M mp cost dn dy dj sy w tail o).
 intros J f m l A B pay h;rewrite choice_ren;apply or_right;eapply live;[exact (transitive _ _ _ _ pay (m _ short))|exact (payment _ _ _ _ _ _ (m _ fund) pay)|exact h].
Qed.
Definition row (one:single) G p q i t y k a b (M:derives G (mod(p 6)(p 9)(p 10)(p 7)))(mp:derives G (frame q))
 (cost:derives G (Le(cap(p 11))(p 6)))(dn:derives G (Le(p 2)(p 11)))(dy:derives G (Le y(p 11)))(len:derives G (Le(p 4)(p 11)))(lc:derives G (Le(p 4)(p 6)))
 (hi:derives G (Le(Succ i)(p 4)))(sy:sc G (p 2)y)(o:derives G (obs q (p 2)t y))(d:derives G (digit p (Succ i)t))
 (data:derives G (fields false p (Succ i)(p 2)t k a b)):derives G (choice p i (p 2)y).
Proof.
 pose (h:=and_right _ _ _ (and_right _ _ _ data)).
 eapply or_elim;[exact (ArithmeticHeadPathFront.front _ _ _ _ _ _ _ _ _ (and_right _ _ _ (and_right _ _ _ M))h)|apply or_left|].
 - eapply found_at;[apply under;exact hi|apply under;exact lc|apply under;exact d|eapply and_right;apply here|apply under;exact data].
 - eapply (ArithmeticBoundedQuantifierBlocks.eliminate 3);[|apply here];unfold ArithmeticQuantifierBlocks.raise;rewrite choice_ren.
   match goal with |-derives (?F::?K) _=>pose (v:=here K F);pose (f:=fun j:nat=>3+j);assert (m:ext G (F::K) f) by (intros Z z;apply under,ArithmeticBoundedQuantifierBlocks.push,under;exact z) end.
   pose proof (m _ M) as mm;rewrite ArithmeticFusedSymbolicRoundHeadStore.models_ren in mm.
   pose proof (m _ mp) as m0;rewrite ArithmeticParallelPassObservation.frame_rename in m0;pose proof (m _ o) as oo;rewrite ArithmeticParallelPassObservation.obs_rename in oo.
   pose proof (m _ data) as dd;rewrite fields_ren,binary_rename in dd || rewrite fields_ren in dd.
   pose proof (m _ cost) as pp;cbn [rename_formula] in pp;unfold cap in pp;rewrite ArithmeticTermTowerBounds.iterate_rename in pp.
   eapply (positive one _ (ren f p)(ren f q)(rn f i)(rn f t)(rn f y)(rn f k)(rn f a)(rn f b)(Var 0)(Var 1)(Var 2) mm m0 pp (m _ dn)(m _ dy)(m _ len)(m _ hi)
   (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sy)oo dd);[eapply and_left;exact v| |do 2 eapply and_right;exact v].
   pose proof (and_left _ _ _ (and_right _ _ _ v)) as ph;unfold ArithmeticClauseFormula.up in ph;rewrite binary_rename in ph;exact ph.
Qed.
End ArithmeticFusedSymbolicRoundExposureStep.
Print Assumptions ArithmeticFusedSymbolicRoundExposureStep.row.

(** The normal classifier of a generated operand comes from the caller. The
    two independent substitutions can name any physical digit of its history. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticHereditaryNormalSetup ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticSubstitutionCrossModel ArithmeticSourceModelWitnesses
 ArithmeticDevelopedReadback ArithmeticDevelopedReadbackFixed ArithmeticDevelopedReadbackSupply ArithmeticDevelopedReadbackAgreement ArithmeticDevelopedOperandRow ArithmeticDevelopedOperandHistory
 ArithmeticDevelopedClassifierCaller ArithmeticDevelopedClassifierGrades ArithmeticGuardedSubstitutionSweep ArithmeticProjectedRawInput ArithmeticParallelPassObservation
 ArithmeticFusedSymbolicClassifierAdvance ArithmeticFusedSymbolicReadProduct ArithmeticGreedyBetaInterfaces ArithmeticSourceStageSelection ArithmeticDomainSyntax
 ArithmeticNormalHistorySyntax ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticTypedSourcePackets ArithmeticNeutralClassifierReadback ArithmeticCapturedLowerEntry.
Module ArithmeticDevelopedOperandComparison.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren.
Local Abbreviation read:=ArithmeticDevelopedReadbackSupply.reading. Local Abbreviation nfread:=ArithmeticTypedSourcePackets.read.
Local Abbreviation raw:=ArithmeticGuardedSubstitutionSweep.raw. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation model0 W R:=(model W R(Succ W)). Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history.
Local Abbreviation frame:=ArithmeticParallelPassObservation.frame. Local Abbreviation digit:=ArithmeticBoundedDigits.digitF.
Local Abbreviation pi:=(binary TPi). Local Abbreviation adv:=ArithmeticFusedSymbolicClassifierAdvance.advanced.
Local Abbreviation prod:=ArithmeticFusedSymbolicReadProduct.product. Local Abbreviation interface:=ArithmeticGreedyBetaInterfaces.interface.
Local Ltac lift m a law:=let h:=fresh in pose proof(m _ a) as h;rewrite law in h;exact h.
Definition align G Q P b W R n B z d u X target e value
 (mq:derives G(conditions Q))(mp:derives G(conditions P))
 (row:derives G(ArithmeticDevelopedOperandRow.row (syntax_bound Q)(syntax_table Q)(normal_bound Q)(normal_table Q)b n B z d u X))
 (mr:derives G(model0 W R))(sub:derives G(raw W R B z target))(rd:derives G(read P b n target e value)):derives G(Eq value u).
Proof.
 eapply(ArithmeticDevelopedOperandRow.open_row _ _ _ _ _ _ _ _ _ _ _ _ _ row);intros J f t m _ _ old cert.
 pose proof(m _ mq) as mq1;rewrite conditions_rename in mq1.
 pose proof(m _ mp) as mp1;rewrite conditions_rename in mp1.
 pose(Q1:=rename_parameters f Q);pose(P1:=rename_parameters f P).
 pose(eq:=ArithmeticSubstitutionCrossModel.unique J (syntax_bound Q1)(syntax_table Q1)(rn f W)(rn f R) Zero(rn f z)(rn f B)t(rn f target)
 (original_model _ _ mq1)ltac:(lift m mr model_rename) old ltac:(lift m sub ArithmeticGuardedSubstitutionSweep.raw_ren)).
 eapply(ArithmeticDevelopedReadback.open_result _ (ArithmeticDevelopedReadbackFixed.tables (normal_bound Q1)(normal_table Q1))b _ _ _ _ _ cert).
 intros K g c more _ got;pose(comp:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m more).
 pose proof(comp _ rd) as rd0;rewrite ArithmeticDevelopedReadbackSupply.reading_ren in rd0.
 pose proof(more _ eq) as et;cbn [rename_formula] in et;rewrite rename_term_comp in et.
 pose(Q2:=rename_parameters g Q1);pose(fg:=fun i=>g(f i)).
 assert(read2:derives K(read Q2 b (rn fg n)(rn fg target)c(rn fg u))).
 { change (derives K(read Q2 b (rn g(rn f n))(rn g t)c(rn g(rn f u)))) in got;rewrite !rename_term_comp in got.
   eapply ArithmeticFactTransport.transport;[|exact got];repeat first[split|apply eq_reflexivity|exact et|exact tt]. }
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 exact(ArithmeticDevelopedReadbackAgreement.agree K (rename_parameters fg P)Q2 b (rn fg n)(rn fg target)(rn fg e)c(rn fg value)(rn fg u)
 ltac:(lift comp mp conditions_rename)ltac:(lift more mq1 conditions_rename)rd0 read2).
Qed.
Theorem along G P Q b q W R W1 R1 n B x old v len L d u j z target e value
 (mp:derives G(conditions P))(mq:derives G(conditions Q))(fr:derives G(frame q))(sx:sc G n x)(sb:sc G (Succ n)B)
 (mr:derives G(model0 W R))(oldsub:derives G(raw W R B x old))(start:derives G(read P b n old d u))
 (history:derives G(hist(q 0)(q 5)n x v len L))(index:derives G(Le j len))(named:derives G(digit L(Succ(q 0))j z))
 (mr1:derives G(model0 W1 R1))(next:derives G(raw W1 R1 B z target))(end0:derives G(read Q b n target e value)):derives G(Eq value u).
Proof.
 eapply(ArithmeticDevelopedOperandHistory.at_digit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mp fr sx sb mr oldsub start history index named).
 intros J f Y X m my row;eapply(align J Y (rename_parameters f Q)b (rn f W1)(rn f R1) _ _ _ _ _ X (rn f target)(rn f e) _
 my ltac:(lift m mq conditions_rename) row ltac:(lift m mr1 model_rename)ltac:(lift m next ArithmeticGuardedSubstitutionSweep.raw_ren)
 ltac:(lift m end0 ArithmeticDevelopedReadbackSupply.reading_ren)).
Qed.
Theorem caller G P q W R n B x old new U t A C price terminal dom cod sh root D a b r I av bv v len L j z target e value
 (mp:derives G(conditions P))(fr:derives G(frame q))(sx:sc G n x)(sb:sc G (Succ n)B)
 (ad:adv G n B x old new)(path:prod G n U t A C price old terminal dom cod sh)(source:interface G root n D dom cod(pi a b)r I a b av bv)
 (history:derives G(hist(q 0)(q 5)n x v len L))(index:derives G(Le j len))(named:derives G(digit L(Succ(q 0))j z))
 (mr:derives G(model0 W R))(next:derives G(raw W R B z target))(end0:derives G(nfread P n target e value)):derives G(Eq value(pi a b)).
Proof.
 eapply(ArithmeticDevelopedClassifierCaller.at_product _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ad path source).
 intros J f Y d c m my fee _ reading;destruct ad as [V T mt subst _ _ _ _ _ _ _ _].
 exact(along J Y (rename_parameters f P) true (ren f q)(rn f V)(rn f T)(rn f W)(rn f R)(rn f n)(rn f B)(rn f x)(rn f new)
 (rn f v)(rn f len)(rn f L)c(rn f(pi a b))(rn f j)(rn f z)(rn f target)(rn f e)(rn f value)
 my ltac:(lift m mp conditions_rename)ltac:(lift m fr ArithmeticParallelPassObservation.frame_rename)
 (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sx)(ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sb)
 ltac:(lift m mt model_rename)ltac:(lift m subst ArithmeticGuardedSubstitutionSweep.raw_ren)reading
 ltac:(lift m history ArithmeticNormalHistorySyntax.history_rename)(m _ index)ltac:(lift m named ArithmeticBoundedDigitSubstitution.bounded_digit_rename)
 ltac:(lift m mr model_rename)ltac:(lift m next ArithmeticGuardedSubstitutionSweep.raw_ren)ltac:(lift m end0 ArithmeticTypedSourcePackets.read_rename)).
Qed.
Theorem callee_row G Q q s body x h y e original old new U t A C price terminal dom cod sh root a b r I av bv v len L j
 (mq:derives G(conditions Q))(fr:derives G(frame q))(sx:sc G (s 0)original)(sb:sc G (Succ(s 0))(s 4))
 (ad:adv G (s 0)(s 4)original old new)(path:prod G (s 0)U t A C price old terminal dom cod sh)
 (src:interface G root (s 0)(s 1)dom cod(pi a b)r I a b av bv)
 (history:derives G(hist(q 0)(q 5)(s 0)original v len L))(idx:derives G(Le j len))(named:derives G(digit L(Succ(q 0))j(s 2)))
 (row:derives G(ArithmeticCapturedLowerEntry.row Q s body x h y e)):
 derives G(And(Eq(s 6)(pi a b))(fact(syntax_table Q)(Succ(syntax_bound Q))Maximum[Succ av;bv;s 10])).
Proof.
 assert (result:derives G(ArithmeticNeutralClassifierReadback.pair (syntax_bound Q)(syntax_table Q)(normal_bound Q)(normal_table Q)(s 0)(s 2)(s 4)(s 6)y e)) by
 (do 9 eapply and_right;exact row).
 eapply(ArithmeticDevelopedClassifierGrades.formed_row _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mq row src).
 eapply(caller G Q q (syntax_bound Q)(syntax_table Q)(s 0)(s 4)original old new U t A C price terminal dom cod sh root(s 1)a b r I av bv v len L j(s 2)y e(s 6)
 mq fr sx sb ad path src history idx named (original_model _ _ mq)(and_left _ _ _ result)(and_right _ _ _ result)).
Qed.
End ArithmeticDevelopedOperandComparison.
Print Assumptions ArithmeticDevelopedOperandComparison.along.
Print Assumptions ArithmeticDevelopedOperandComparison.caller.
Print Assumptions ArithmeticDevelopedOperandComparison.callee_row.

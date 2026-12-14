(** Compare the caller's original component grades with the actual callee
    classifier reading. The incoming and outgoing substitution values can
    differ, and the readback checkers and script lengths are independent. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticDomainSyntax
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets ArithmeticTypedSourceProductTyping
 ArithmeticWorkerBodyLabelledLambda ArithmeticBetaProductTyping ArithmeticGreedyProductGrades ArithmeticGreedyClassifierGrades ArithmeticGreedyBetaInterfaces
 ArithmeticDevelopedReadbackAgreement ArithmeticDevelopedClassifierCaller ArithmeticFusedSymbolicReadProduct ArithmeticFusedSymbolicClassifierAdvance
 ArithmeticCapturedLowerEntry ArithmeticNeutralClassifierReadback ArithmeticSubstitutionCrossModel ArithmeticSourceModelWitnesses.
Module ArithmeticDevelopedClassifierGrades.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term. Local Abbreviation read:=ArithmeticTypedSourcePackets.read. Local Abbreviation pi:=(binary TPi).
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation sort:=(unary TSort). Local Abbreviation xt:=(binary GExtend).
Local Abbreviation typed:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted.
Local Abbreviation raw Q op xs:=(fact (syntax_table Q)(Succ(syntax_bound Q))op xs).
Local Abbreviation interface:=ArithmeticGreedyBetaInterfaces.interface. Local Abbreviation prod:=ArithmeticFusedSymbolicReadProduct.product.
Local Abbreviation adv:=ArithmeticFusedSymbolicClassifierAdvance.advanced.
Local Ltac lift m a law:=let h:=fresh in pose proof(m _ a) as h;rewrite law in h;exact h.
Local Ltac field a:=first[exact a|exact(and_left _ _ _ a)|let x:=constr:(and_right _ _ _ a) in field x].
Theorem at_read G P n B v old new U t A C d terminal dom cod sh q D a b j L av bv e y
 (mp:derives G(conditions P))(ad:adv G n B v old new)(path:prod G n U t A C d old terminal dom cod sh)
 (caller:interface G q n D dom cod(pi a b)j L a b av bv)(reading:derives G(read P n new e y)):derives G(Eq y(pi a b)).
Proof.
 eapply(ArithmeticDevelopedClassifierCaller.at_product _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ad path caller).
 intros J f Q k c m mq _ _ r;exact(ArithmeticDevelopedReadbackAgreement.agree J (rename_parameters f P)Q true (rn f n)(rn f new)(rn f e)c(rn f y)(rn f(pi a b))
 ltac:(lift m mp conditions_rename) mq ltac:(lift m reading ArithmeticTypedSourcePackets.read_rename) r).
Qed.
Definition maxima G P Q R n D a b sa av sb bv c h
 (mp:derives G(conditions P))(mq:derives G(conditions Q))(mr:derives G(conditions R))
 (fa:derives G(sorted P n D a sa av))(fb:derives G(sorted Q (Succ n)(xt D a)b sb bv))
 (nf0:derives G(nf R n(pi a b)))(ty:derives G(typed R n D(pi a b)(sort c)))(cv:derives G(raw R Natural [c;h])):
 derives G(raw R Maximum [Succ av;bv;h]).
Proof.
 eapply(ArithmeticBetaProductTyping.at_sort G R n D a b (sort c)c h _ mr nf0 ty (eq_reflexivity _ _)cv).
 intros J f p i r j m component;pose(R1:=rename_parameters f R).
 pose proof(m _ mr) as mr1;rewrite conditions_rename in mr1.
 pose proof(m _ fa) as fa1;rewrite ArithmeticWorkerBodyLabelledLambda.sorted_rename in fa1.
 pose proof(m _ fb) as fb1;rewrite ArithmeticWorkerBodyLabelledLambda.sorted_rename,ArithmeticBinaryConstructors.binary_rename in fb1.
 assert(s1:derives J(sorted R1 (rn f n)(rn f D)(rn f a)p i)) by (apply and_intro;field component).
 assert(s2:derives J(sorted R1 (Succ(rn f n))(xt(rn f D)(rn f a))(rn f b)r j)) by (apply and_intro;field component).
 pose(e1:=ArithmeticGreedyClassifierGrades.agree J (rename_parameters f P)R1 _ _ _ _ _ _ _ _ ltac:(lift m mp conditions_rename)mr1 (eq_reflexivity _ _)fa1 s1).
 pose(e2:=ArithmeticGreedyClassifierGrades.agree J (rename_parameters f Q)R1 _ _ _ _ _ _ _ _ ltac:(lift m mq conditions_rename)mr1 (eq_reflexivity _ _)fb1 s2).
 rewrite fact_rename;cbn [map rename_term].
 eapply (ArithmeticFactTransport.transport _ _ _ Maximum [Succ i;j;rn f h]);[|field component].
 split;[apply ArithmeticEquality.successor,symmetry;exact e1|split;[apply symmetry;exact e2|split;[apply eq_reflexivity|exact tt]]].
Qed.
Definition formed_row G Q s body x k y e dom cod q a b j L av bv
 (mq:derives G(conditions Q))(row:derives G(ArithmeticCapturedLowerEntry.row Q s body x k y e))
 (caller:interface G q (s 0)(s 1)dom cod(pi a b)j L a b av bv)(shape:derives G(Eq(s 6)(pi a b))):
 derives G(And(Eq(s 6)(pi a b))(raw Q Maximum [Succ av;bv;s 10])).
Proof.
 pose(target:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ row))))).
 destruct caller as [_ _ P u sa k1 L1 [mp _ na fa ha] R w sb k2 L2 [mr _ nb fb hb]].
 apply and_intro;[exact shape|eapply (maxima G P R Q (s 0)(s 1)a b sa av sb bv (s 9)(s 10) mp mr mq fa fb)].
 - eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ target)];repeat first[split|apply eq_reflexivity|exact shape|exact tt].
 - eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ target)];repeat first[split|apply eq_reflexivity|exact shape|exact tt].
 - field row.
Qed.
Theorem at_row G Q s body x k y e old new U t A C d terminal dom cod sh q a b j L av bv
 (mq:derives G(conditions Q))(row:derives G(ArithmeticCapturedLowerEntry.row Q s body x k y e))
 (ad:adv G (s 0)(s 4)(s 2)old new)(path:prod G (s 0)U t A C d old terminal dom cod sh)
 (caller:interface G q (s 0)(s 1)dom cod(pi a b)j L a b av bv):
 derives G(And(Eq(s 6)(pi a b))(raw Q Maximum [Succ av;bv;s 10])).
Proof.
 assert (r:derives G(ArithmeticNeutralClassifierReadback.pair (syntax_bound Q)(syntax_table Q)(normal_bound Q)(normal_table Q)(s 0)(s 2)(s 4)(s 6)y e)) by (do 9 eapply and_right;exact row).
 pose(eq:=ArithmeticSubstitutionCrossModel.unique _ _ _ _ _ Zero (s 2)(s 4)y new (original_model _ _ mq)
 (ArithmeticFusedSymbolicClassifierAdvance.original _ _ _ _ _ _ ad)(and_left _ _ _ r)(ArithmeticFusedSymbolicClassifierAdvance.value _ _ _ _ _ _ ad)).
 assert(rd:derives G(read Q (s 0)new e(s 6))) by (eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ r)];repeat first[split|apply eq_reflexivity|exact eq|exact tt]).
 pose(shape:=at_read _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mq ad path caller rd).
 exact(formed_row _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mq row caller shape).
Qed.
End ArithmeticDevelopedClassifierGrades.
Print Assumptions ArithmeticDevelopedClassifierGrades.at_read.
Print Assumptions ArithmeticDevelopedClassifierGrades.at_row.

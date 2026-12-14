(** Positive dependent application from earlier typings of its two operands.
    The structural child for the source domain is allowed to live in the final
    table. The lambda's earlier rule supplies the matching local domain grade. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedReplacementSyntax ArithmeticTypedSingleSetup ArithmeticTypedLiftSetup ArithmeticFactTransport
 ArithmeticElementaryNormalTypeNaturality ArithmeticFusedRankOneClassifierAlignment ArithmeticFusedBinderAssembly ArithmeticHereditaryFunctionLeaves ArithmeticJointStructuralCases ArithmeticFusedBetaReset ArithmeticFusedRankOneBeta
 ArithmeticFusedRankOneDependentApplication ArithmeticFusedCompactVariableOrigin ArithmeticFusedCompactDomain.
Module ArithmeticFusedCompactApplication.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax.
Local Abbreviation src:=ArithmeticTypedSingleSetup.source.
Local Abbreviation Pi:=(binary TPi).
Local Abbreviation Lam:=(binary TLam).
Local Abbreviation Ext:=(binary GExtend).
Local Abbreviation Sort:=(unary TSort).
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
Definition child_grade G P N Q r k C n D E A X V a av (MP:derives G (conditions P)) (MN:derives G (conditions N)) (MQ:derives G (conditions Q))
 (PQ:derives G (Le (syntax_bound P) (syntax_bound Q))) (NA:derives G (ArithmeticCheckerFacts.fact (syntax_table P) (Succ (syntax_bound P)) Natural [a;av]))
 (DA:derives G (ArithmeticTypedReplacementSyntax.point P Q (worker_bound N) (worker_table N) r k C n D E A (Sort a) X V)):
 derives G (ArithmeticFusedCompactDomain.grade Q n D X a av).
Proof.
 pose proof (ArithmeticHereditaryFunctionLeaves.sort_value G (ArithmeticFusedBinderAssembly.worker N) r n E a V (ArithmeticFusedBinderAssembly.functional _ _ MN) ltac:(get DA)) as EQ.
 apply and_intro;[|exact (ArithmeticJointStructuralCases.original_fact G P Q Natural [a;av] MP MQ PQ NA)].
 eapply ArithmeticFactTransport.transport;[|exact (ltac:(get DA):derives G (typing Q n D X V))].
 do 3 (split;[apply eq_reflexivity|]);split;[apply symmetry;exact EQ|exact tt].
Defined.
Definition contract G P S N Q k C t ann body A X V a av b bv f
 (MS:derives G (ArithmeticTypedSingleSetup.conditions S)) (MP:derives G (conditions P))
 (H:derives G (ArithmeticFusedRankOneDependentApplication.data P N Q k C t ann body b f bv))
 (RM:derives G (ArithmeticFusedRankOneBeta.room (ArithmeticTypedSingleSetup.new_source S) (ArithmeticTypedSingleSetup.target S) N (f 0) (f 19) ann body X (f 8) (f 9)))
 (SF:derives G (ArithmeticFusedCompactVariableOrigin.typed (src S) (f 0) (f 19) (Lam ann body) (Pi X (f 8))))
 (SU:derives G (ArithmeticFusedCompactVariableOrigin.typed (src S) (f 0) (f 19) (f 9) X))
 (KS:derives G (Le (syntax_bound (src S)) (syntax_bound Q))) (KN:derives G (Le (normal_bound (src S)) (normal_bound Q)))
 (PS:derives G (Le (syntax_bound P) (syntax_bound Q)))
 (NO:derives G (normal P k (binary TApp t (f 5)))) (ND:derives G (normal P k A))
 (TD:derives G (typing P k C A (Sort a))) (TB:derives G (typing P (Succ k) (Ext C A) (f 4) (Sort b)))
 (NA:derives G (ArithmeticCheckerFacts.fact (syntax_table P) (Succ (syntax_bound P)) Natural [a;av]))
 (FH:derives G (ArithmeticTypedReplacementSyntax.head_change P (Succ Zero) k C t (Pi A (f 4)) (Lam ann body)))
 (DA:derives G (ArithmeticTypedReplacementSyntax.point P Q (worker_bound N) (worker_table N) (Succ Zero) k C (f 0) (f 19) (f 2) A (Sort a) X V)):
 derives G (ArithmeticFusedRankOneDependentApplication.result P N Q k C t body f).
Proof.
 assert (MQ:derives G (conditions Q)) by (get H).
 assert (HI:derives G (ArithmeticFusedRankOneClassifierAlignment.natural N Q f)) by (get H).
 pose proof (ArithmeticElementaryNormalTypeNaturality.ready G N _ HI) as MN.
 assert (MK:derives G (conditions (src S))) by exact (ArithmeticTypedLiftSetup.source_model _ _ (ArithmeticTypedSingleSetup.models _ _ MS)).
 pose proof (child_grade _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ MP MN MQ PS NA DA) as BG.
 pose proof (ArithmeticFusedCompactDomain.domain G (src S) Q (f 0) (f 19) ann body X (f 8) a av
 ltac:(apply and_intro;[exact MK|apply and_intro;[exact MQ|apply and_intro;assumption]]) BG (and_left _ _ _ SF)) as KG.
 apply (ArithmeticFusedRankOneDependentApplication.contract G P S N Q k C t ann body X b f av bv MS H RM (and_left _ _ _ SU)).
 eapply (ArithmeticFusedBetaReset.beta G P S Zero k C t (f 5) (f 9) A (f 4) ann body X (f 8) (f 0) (f 19) a av b bv);
 [exact MP|exact MS|exact NO|exact ND|exact TD|exact TB|exact NA|get H|exact FH|get SF|get SF|get KG|get SU|get SU|get KG|apply zero].
Defined.
End ArithmeticFusedCompactApplication.
Print Assumptions ArithmeticFusedCompactApplication.contract.

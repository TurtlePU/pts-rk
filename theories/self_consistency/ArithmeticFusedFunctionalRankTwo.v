(** A function passed to a function of grade at most two consumes a
    grade-zero operand on its next use. Construct its complete dependent
    application, with both body and classifier outputs, in the observer. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticTypedEnvironmentSyntax ArithmeticTypingFunctionality
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedSingleSetup ArithmeticTypedLiftSetup ArithmeticTypedProductGrades
 ArithmeticWorkerBodyParallelResetGrade ArithmeticFusedZeroHead ArithmeticFusedFunctionalArgument ArithmeticFusedZeroFrameWitnesses ArithmeticFusedRankOneBeta
 ArithmeticGuardedArgumentWorker ArithmeticFusedWorkerStep.
Module ArithmeticFusedFunctionalRankTwo.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation src:=ArithmeticTypedSingleSetup.source.
Local Abbreviation dst:=ArithmeticTypedSingleSetup.target.
Local Abbreviation born:=ArithmeticTypedSingleSetup.new_source.
Local Abbreviation md:=ArithmeticTypedSingleSetup.conditions.
Local Abbreviation ren:=ArithmeticTypedSingleSetup.rename_parameters.
Local Abbreviation lam:=(binary TLam).
Local Abbreviation pi:=(binary TPi).
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation one:=(Succ Zero).
Local Abbreviation two:=(Succ one).
Local Abbreviation fields:=ArithmeticWorkerBodyParallelResetGrade.fields.
Local Abbreviation exposed:=ArithmeticWorkerBodyParallelResetGrade.exposed.
Local Abbreviation next:=ArithmeticFusedFunctionalArgument.next.
Local Abbreviation room:=ArithmeticFusedRankOneBeta.room.
Local Abbreviation size:=ArithmeticFusedRankOneBeta.output.
Local Abbreviation done N n D U v B z:=(ArithmeticFusedWorkerStep.completed N (size n v B z) Zero n D U v B z).
Local Abbreviation rn:=rename_term.
Local Abbreviation move:=ArithmeticFusedZeroFrameWitnesses.move.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let T:=constr:(and_right _ _ _ H) in get T].
Local Ltac eqs:=repeat first [split|apply eq_reflexivity|assumption|exact tt].

Record call G H N n D U v X B z:Type:=Call {
 single:derives G (md H);
 observer:derives G (conditions N);
 allowance:derives G (room (born H) (dst H) N n D U v U B z);
 operand:derives G (nf (src H) n (lam U v));
 actual:derives G (Eq X (pi U B));
 argument:derives G (typing (src H) n D z U);
 normal:derives G (nf (src H) n z)}.
Arguments single {G H N n D U v X B z} _.
Arguments observer {G H N n D U v X B z} _.
Arguments allowance {G H N n D U v X B z} _.
Arguments operand {G H N n D U v X B z} _.
Arguments actual {G H N n D U v X B z} _.
Arguments argument {G H N n D U v X B z} _.
Arguments normal {G H N n D U v X B z} _.
Definition typed G H N n D U v X B z (M:derives G (md H)) (J:derives G (conditions N))
 (W:derives G (room (born H) (dst H) N n D U v U B z)) (NV:derives G (nf (src H) n (lam U v)))
 (hold:derives G (typing (src H) n D (lam U v) X)) (use:derives G (typing (src H) n D (lam U v) (pi U B)))
 (TZ:derives G (typing (src H) n D z U)) (NZ:derives G (nf (src H) n z)):call G H N n D U v X B z.
Proof. constructor;try assumption. pose proof (ArithmeticTypedLiftSetup.source_model _ _ (ArithmeticTypedSingleSetup.models _ _ M)) as mq.
 exact (ArithmeticTypingFunctionality.type_unique _ _ _ _ _ _ _ _ _ _ (original_model _ _ mq) (normal_model _ _ mq) hold use).
Qed.
Definition transfer G K f (m:move G K f) H N n D U v X B z (C:call G H N n D U v X B z):call K
 (ren f H)(rename_parameters f N)(rn f n)(rn f D)(rn f U)(rn f v)(rn f X)(rn f B)(rn f z).
Proof. constructor.
 - rewrite <-ArithmeticTypedSingleSetup.conditions_rename;exact (m _ (single C)).
 - rewrite <-conditions_rename;exact (m _ (observer C)).
 - pose proof (m _ (allowance C)) as w;rewrite ArithmeticFusedRankOneBeta.room_ren in w;exact w.
 - pose proof (m _ (operand C)) as a;rewrite ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticBinaryConstructors.binary_rename in a;exact a.
 - pose proof (m _ (actual C)) as e;cbn [rename_formula] in e;rewrite ArithmeticBinaryConstructors.binary_rename in e;exact e.
 - pose proof (m _ (argument C)) as a;rewrite typing_rename in a;exact a.
 - pose proof (m _ (normal C)) as a;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in a;exact a.
Qed.
Definition at_fields G H N n D U v X B z i C a p b s (K:call G H N n D U v X B z) (I:derives G (Le i one))
 (F:derives G (fields (src H) n D U v X i C a p b s)):derives G (done N n D U v B z).
Proof.
 pose proof (ArithmeticTypedLiftSetup.source_model _ _ (ArithmeticTypedSingleSetup.models _ _ (single K))) as mq.
 pose proof (ArithmeticFusedZeroHead.children _ _ ArithmeticBinaryConstructors.LamNode n U v mq (operand K)) as children.
 assert (eq:derives G (Eq C B)) by (eapply ArithmeticBinaryConstructors.binary_second;eapply transitivity;[apply symmetry;exact (ltac:(get F):derives G (Eq X (pi U C)))|exact (actual K)]).
 assert (ty:derives G (typing (src H) (Succ n)(ext D U) v B)) by
 (eapply ArithmeticFactTransport.transport;[|exact (ltac:(get F):derives G (typing (src H) (Succ n)(ext D U) v C))];eqs).
 assert (bounds:derives G (ArithmeticTypedProductGrades.bounds p s i)) by (get F).
 eapply (ArithmeticGuardedArgumentWorker.run G H N n D U z a p v B);[exact (single K)|exact (observer K)|exact (allowance K)|get F|
 eapply and_left;exact children|exact (argument K)|exact (normal K)|get F| |exact ty|eapply and_right;exact children].
 apply imp_intro,under,ArithmeticDiscreteOrder.reflects;eapply transitive;[eapply and_left;exact bounds|exact I].
Qed.
Definition inner G H N n D U v X B z i (K:call G H N n D U v X B z) (I:derives G (Le i one))
 (F:derives G (exposed (src H) n D U v X i)):derives G (done N n D U v B z).
Proof.
 eapply (eliminate 5 (normal_bound (src H)));[|exact F];unfold raise;rewrite ArithmeticFusedWorkerStep.completed_rename,ArithmeticFusedRankOneBeta.output_ren.
 match goal with |-derives (?A::?ctx) _=>pose (mv:=ArithmeticFusedZeroFrameWitnesses.raised 5 (normal_bound (src H)) G A) end.
 eapply at_fields;[exact (transfer _ _ _ mv _ _ _ _ _ _ _ _ _ K)|exact (mv _ I)|apply here].
Qed.
Theorem rank_two G H N n D A t X Z U v r B z (K:call G H N n D U v X B z) (L:derives G (Le r two))
 (F:derives G (next H n D A t X Z U v r)):derives G (done N n D U v B z).
Proof.
 eapply (eliminate 5 (normal_bound (src H)));[|exact F];unfold raise;rewrite ArithmeticFusedWorkerStep.completed_rename,ArithmeticFusedRankOneBeta.output_ren.
 match goal with |-derives (?A0::?ctx) _=>pose (mv:=ArithmeticFusedZeroFrameWitnesses.raised 5 (normal_bound (src H)) G A0);pose proof (here ctx A0) as pt end.
 pose proof (and_left _ _ _ pt) as ff.
 assert (bounds:derives _ (ArithmeticTypedProductGrades.bounds (Var 2)(Var 0)(up 5 r))) by (get ff).
 eapply (inner _ _ _ _ _ _ _ _ _ _ (Var 2));[exact (transfer _ _ _ mv _ _ _ _ _ _ _ _ _ K)| |get pt].
 apply ArithmeticDiscreteOrder.reflects;eapply transitive;[eapply and_left;exact bounds|exact (mv _ L)].
Qed.
End ArithmeticFusedFunctionalRankTwo.
Print Assumptions ArithmeticFusedFunctionalRankTwo.rank_two.

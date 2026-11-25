(** Contract a selected grade-two lambda with a new normalized argument.
    The original operand typing determines the domain grade at this call. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticSourceBinderOffsets ArithmeticFusedHigherReturnCost ArithmeticFusedHigherRankTwoLambda ArithmeticFusedHigherRankTwoHistory
 ArithmeticParallelPassObservation ArithmeticTypedSourceParallelContractum ArithmeticSourceTypedEndpoint ArithmeticSelectedCodomainLeaves ArithmeticOuterCodomainVariable.
Module ArithmeticFusedHigherRankTwoCall.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation one:=(Succ Zero). Local Abbreviation two:=(Succ one). Local Abbreviation rn:=rename_term.
Local Abbreviation room:=ArithmeticFusedHigherReturnCost.room. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation arg:=ArithmeticSourceBinderOffsets.input.
Local Abbreviation lam:=(binary TLam). Local Abbreviation pi:=(binary TPi). Local Abbreviation ext:=(binary GExtend).
Local Abbreviation sorted:=ArithmeticSelectedCodomainLeaves.sorted. Local Abbreviation next:=ArithmeticTypedSourceParallelContractum.next.
Local Abbreviation frm:=ArithmeticParallelPassObservation.frame. Local Abbreviation typed:=ArithmeticSourceTypedEndpoint.typed.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let a:=constr:(and_right _ _ _ h) in field a].
Local Ltac moved mv d k rule:=pose proof (mv _ d) as k;rewrite rule in k.
Definition run G P N q n D x T s r A t U C c v u z L M l k i j (mp:derives G (conditions P))(fund:derives G (room N v))
 (bs:derives G (Le (syntax_bound P) v))(bn:derives G (Le (normal_bound P) v))(source:derives G (arg P n D x T s r))
 (head:derives G (Eq x (lam A t)))(rank:derives G (Le r two))(type:derives G (Eq T (pi A C)))
 (tu:derives G (ty P n D U A))(nu:derives G (nf P n U))(sc:derives G (sorted P (Succ n)(ext D A)C c))
 (mq:derives G (frm q))(body:derives G (next q n t U L l u))(bd:derives G (Eq l (Succ i)))(form:derives G (next q n C U M k z))(fd:derives G (Eq k (Succ j))):
 derives G (typed N n D u z c).
Proof.
 eapply ArithmeticFusedHigherRankTwoLambda.inner;[exact mp|exact source|exact head|exact rank|exact tu|exact nu|].
 intros J f C1 a av c1 move shape input low rows;rewrite ArithmeticSourceTypedEndpoint.typed_ren.
 moved move mp model conditions_rename;moved move fund room0 ArithmeticFusedHigherReturnCost.room_ren;
 moved move mq pass ArithmeticParallelPassObservation.frame_rename;moved move body b0 ArithmeticTypedSourceParallelContractum.next_rename;
 moved move form f0 ArithmeticTypedSourceParallelContractum.next_rename;moved move sc sort0 ArithmeticOuterCodomainVariable.sorted_ren.
 rewrite ArithmeticBinaryConstructors.binary_rename in sort0.
 pose proof (move _ type) as eq;cbn [rename_formula] in eq;rewrite ArithmeticBinaryConstructors.binary_rename in eq.
 pose (ec:=ArithmeticBinaryConstructors.binary_second J TPi _ _ _ _ (transitivity _ _ _ _ (symmetry _ _ _ shape) eq)).
 eapply ArithmeticFusedHigherRankTwoHistory.run;[exact model|exact room0|exact (move _ bs)|exact (move _ bn)|exact input|exact low| |exact pass|exact b0|exact (move _ bd)|exact f0|exact (move _ fd)].
 apply and_intro;[exact sort0|apply and_intro;[field rows|]].
 eapply ArithmeticFactTransport.transport;[|exact (and_right _ _ _ (and_right _ _ _ rows))];repeat first [split|apply eq_reflexivity|exact ec|exact tt].
Defined.
End ArithmeticFusedHigherRankTwoCall.
Print Assumptions ArithmeticFusedHigherRankTwoCall.run.

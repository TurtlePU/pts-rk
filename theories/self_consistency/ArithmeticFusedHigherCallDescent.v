(** At a later contracted application of a selected lambda, the only open
    child is an actual lambda with grade at least two, strictly below the
    enclosing grade. The two calls share the original resource horizon. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality ArithmeticCheckerProgram
 ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedProductGrades ArithmeticFactTransport
 ArithmeticBinaryConstructors ArithmeticFusedHigherCallCases ArithmeticFusedHigherLambdaDescent ArithmeticFusedHigherReturnCost ArithmeticFusedOuterSourceSelect ArithmeticSourceBinderOffsets
 ArithmeticSourceTypedEndpoint ArithmeticParallelPassObservation ArithmeticTypedSourceParallelContractum ArithmeticSelectedCodomainLeaves ArithmeticOuterCodomainVariable
 ArithmeticFusedZeroFrameWitnesses ArithmeticFusedZeroFrameProvider ArithmeticSingleModelSelection.
Module ArithmeticFusedHigherCallDescent.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation two:=(Succ (Succ Zero)). Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation room:=ArithmeticFusedHigherReturnCost.room. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation arg:=ArithmeticSourceBinderOffsets.input.
Local Abbreviation lam:=(binary TLam). Local Abbreviation pi:=(binary TPi). Local Abbreviation ext:=(binary GExtend).
Local Abbreviation sorted:=ArithmeticSelectedCodomainLeaves.sorted. Local Abbreviation run:=ArithmeticTypedSourceParallelContractum.next.
Local Abbreviation frm:=ArithmeticParallelPassObservation.frame. Local Abbreviation typed:=ArithmeticSourceTypedEndpoint.typed.
Local Abbreviation data:=ArithmeticFusedHigherCallCases.data. Local Abbreviation work:=ArithmeticFusedOuterSourceSelect.work.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let a:=constr:(and_right _ _ _ h) in field a].
Local Ltac moved mv d k rule:=pose proof (mv _ d) as k;rewrite rule in k.
Definition smaller G P N v rank:=forall J f,mv G J f->forall q n D A U a av t C c u z L M l i B b,
 derives J (data (rename_parameters f P)(rename_parameters f N)q n D A U a av t C c (rn f v)u z L M l i)->
 derives J (Eq U (lam B b))->derives J (Le (Succ av)(rn f rank))->
 derives J (Imp (Le two av)(typed (rename_parameters f N)n D u z c)).
Definition contract G P N q n D x T s rank A t U C c v u z L M l i (mp:derives G (conditions P))(fund:derives G (room N v))
 (bs:derives G (Le (syntax_bound P) v))(bn:derives G (Le (normal_bound P) v))(source:derives G (arg P n D x T s rank))
 (head:derives G (Eq x (lam A t)))(type:derives G (Eq T (pi A C)))
 (tu:derives G (ty P n D U A))(nu:derives G (nf P n U))(sc:derives G (sorted P (Succ n)(ext D A)C c))
 (mq:derives G (frm q))(body:derives G (run q n t U L l u))(bd:derives G (Eq l (Succ i)))(form:derives G (run q n C U M l z))
 (recurse:smaller G P N v rank):derives G (typed N n D u z c).
Proof.
 eapply ArithmeticFusedHigherLambdaDescent.open_call;[exact mp|exact source|exact head|exact tu|exact nu|].
 intros J f C1 a av c1 cv move shape input bounds digit rows;rewrite ArithmeticSourceTypedEndpoint.typed_ren.
 moved move mp model conditions_rename;moved move fund room0 ArithmeticFusedHigherReturnCost.room_ren;
 moved move mq pass ArithmeticParallelPassObservation.frame_rename;moved move body b0 ArithmeticTypedSourceParallelContractum.next_rename;
 moved move form f0 ArithmeticTypedSourceParallelContractum.next_rename;moved move sc sort0 ArithmeticOuterCodomainVariable.sorted_ren.
 rewrite ArithmeticBinaryConstructors.binary_rename in sort0.
 pose proof (move _ type) as eq;cbn [rename_formula] in eq;rewrite ArithmeticBinaryConstructors.binary_rename in eq.
 pose (ec:=ArithmeticBinaryConstructors.binary_second J TPi _ _ _ _ (transitivity _ _ _ _ (symmetry _ _ _ shape) eq)).
 assert (ws:derives J (work true (rename_parameters f P)(rn f n)(rn f D)(rn f A)(rn f t)(rn f C)(rn f c))).
 { apply and_intro;[exact sort0|apply and_intro;[field rows|]].
   eapply ArithmeticFactTransport.transport;[|exact (and_right _ _ _ (and_right _ _ _ rows))];repeat first [split|apply eq_reflexivity|exact ec|exact tt]. }
 assert (d:derives J (data (rename_parameters f P)(rename_parameters f N)(ArithmeticParallelPassObservation.ren f q)(rn f n)(rn f D)(rn f A)(rn f U)a av
 (rn f t)(rn f C)(rn f c)(rn f v)(rn f u)(rn f z)(rn f L)(rn f M)(rn f l)(rn f i))) by
 (unfold data;repeat first [assumption|exact (move _ bs)|exact (move _ bn)|exact (move _ bd)|apply and_intro]).
 eapply ArithmeticFusedHigherCallCases.dispatch;[exact d|]. intros K g B b lift literal.
 pose proof (lift _ d) as ds;rewrite ArithmeticFusedHigherCallCases.data_ren,!ArithmeticSingleModelSelection.model_comp,!ArithmeticEquality.rename_term_comp in ds.
 pose proof (lift _ (and_left _ _ _ bounds)) as strict;cbn [rename_formula rename_term] in strict;rewrite ArithmeticEquality.rename_term_comp in strict.
 rewrite ArithmeticSingleModelSelection.model_comp,!ArithmeticEquality.rename_term_comp.
 eapply (recurse K (fun i=>g(f i)) (ArithmeticFusedZeroFrameProvider.compose _ _ _ _ _ move lift));[exact ds|rewrite <-ArithmeticEquality.rename_term_comp;exact literal|exact strict].
Defined.
End ArithmeticFusedHigherCallDescent.
Print Assumptions ArithmeticFusedHigherCallDescent.contract.

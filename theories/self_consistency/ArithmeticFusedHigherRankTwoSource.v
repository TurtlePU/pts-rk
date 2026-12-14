(** Instances of the nested lambda call at the original source beta and
    application observations. Both observations already fund its full worker. *)
From Stdlib Require Import Arith.PeanoNat.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticSourceBinderOffsets
 ArithmeticFusedHigherReturnCost ArithmeticFusedHigherRankTwoSourceRoom ArithmeticFusedHigherRankTwoCall ArithmeticFusedContractedPriceOrigins
 ArithmeticSourceBetaLeafCases ArithmeticSourceBetaCommonRoom ArithmeticSourceApplicationObservations ArithmeticSourceLocations ArithmeticSourceTypedEndpoint
 ArithmeticTypedSourceParallelContractum ArithmeticSelectedCodomainLeaves ArithmeticParallelPassObservation.
Module ArithmeticFusedHigherRankTwoSource.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSourceLocations.ArithmeticSourceLocations.
Local Abbreviation two:=(Succ (Succ Zero)). Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation lam:=(binary TLam). Local Abbreviation pi:=(binary TPi). Local Abbreviation ext:=(binary GExtend).
Local Abbreviation sorted:=ArithmeticSelectedCodomainLeaves.sorted. Local Abbreviation next:=ArithmeticTypedSourceParallelContractum.next.
Local Abbreviation frm:=ArithmeticParallelPassObservation.frame. Local Abbreviation typed:=ArithmeticSourceTypedEndpoint.typed.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let a:=constr:(and_right _ _ _ h) in field a].
Definition call G P N q n D x T r:=forall A t U C c u z L M l k i j,derives G (Eq x (lam A t))->derives G (Le r two)->derives G (Eq T (pi A C))->
 derives G (ty P n D U A)->derives G (nf P n U)->derives G (sorted P (Succ n)(ext D A)C c)->
 derives G (next q n t U L l u)->derives G (Eq l (Succ i))->derives G (next q n C U M k z)->derives G (Eq k (Succ j))->derives G (typed N n D u z c).
Definition at_source G P N q n D x T s r v
 (mp:derives G (conditions P))(fund:derives G (ArithmeticFusedHigherReturnCost.room N v))(bs:derives G (Le (syntax_bound P) v))
 (bn:derives G (Le (normal_bound P) v))(source:derives G (ArithmeticSourceBinderOffsets.input P n D x T s r))(mq:derives G (frm q)):
 call G P N q n D x T r.
Proof. intros A t U C c u z L M l k i j head high product arg norm sort0 body lenb form lenf.
 eapply ArithmeticFusedHigherRankTwoCall.run;[exact mp|exact fund|exact bs|exact bn|exact source|exact head|exact high|exact product|exact arg|exact norm|
 exact sort0|exact mq|exact body|exact lenb|exact form|exact lenf]. Defined.
Definition beta G e a b c r d i j w p wa wc wt wx v q l h u z (obs:ArithmeticSourceBetaLeafCases.observations G e a b c r d i j w p wa wc wt wx v q l h u z):
 call G (at_model w)(at_model b) (ArithmeticTypedSourceParallelContractum.shared v q) (p 2)(p 3)(wx 7)(wa 7)(p 12).
Proof.
 pose (base:=ArithmeticSourceBetaCommonRoom.available _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs).
 eapply at_source;[eapply ArithmeticSourceBetaCommonRoom.source_model;exact base|eapply ArithmeticFusedHigherRankTwoSourceRoom.beta;exact obs|
 eapply ArithmeticSourceBetaCommonRoom.syntax_paid;exact base|eapply ArithmeticSourceBetaCommonRoom.normal_paid;exact base|
 exact (ArithmeticSourceBinderOffsets.beta_input _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs)|
 eapply ArithmeticTypedSourceParallelContractum.shared_model;exact (ArithmeticSourceBetaLeafCases.frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs)]. Defined.
Definition application G b e mid stop r d h C p w s mode v q j l u z
 (obs:ArithmeticSourceApplicationObservations.observations G b e mid stop r d h C p w s mode v q j l u z):
 call G (at_model mid)(at_model stop) (ArithmeticTypedSourceParallelContractum.shared v q) (p 0)(p 1)(w 2)(w 10)(w 15).
Proof.
 pose (base:=ArithmeticSourceApplicationObservations.paid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs).
 pose (price:=ArithmeticFusedContractedPriceOrigins.application 0 ltac:(apply Nat.leb_le;vm_compute;reflexivity) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs).
 pose (fields:=and_left _ _ _ price).
 eapply at_source;[field base|eapply ArithmeticFusedHigherRankTwoSourceRoom.application;exact obs|field fields|field fields|
 exact (ArithmeticSourceBinderOffsets.application_input _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs)|
 eapply ArithmeticTypedSourceParallelContractum.shared_model;exact (ArithmeticSourceApplicationObservations.frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs)]. Defined.
End ArithmeticFusedHigherRankTwoSource.
Print Assumptions ArithmeticFusedHigherRankTwoSource.beta.
Print Assumptions ArithmeticFusedHigherRankTwoSource.application.

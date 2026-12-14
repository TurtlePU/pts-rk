(** A zero action word contains only lifted sweeps. If its starting
    decoration has cap zero, all its sweeps preserve the original pair. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions
 ArithmeticDigitBounds ArithmeticFactTransport ArithmeticBoundedQuantifierBlocks ArithmeticCheckerFacts
 ArithmeticRankedOccurrenceInduction ArithmeticRankedRedexProgram ArithmeticRankedRedexCases
 ArithmeticOccurrenceRoutes ArithmeticOccurrenceRouteInduction ArithmeticOccurrenceRouteLive ArithmeticOccurrenceRouteBudget
 ArithmeticRetainedRouteSyntax ArithmeticLiftedPassConstructors ArithmeticLiftedPassProgram ArithmeticTableAppend
 ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticFusedSymbolicZeroSweepSyntax ArithmeticFusedSymbolicZeroSweep.
Module ArithmeticFusedSymbolicZeroSuffix.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs := (nat -> term).
Local Abbreviation obs := ArithmeticRetainedRouteSyntax.pass.
Local Abbreviation row := ArithmeticFusedSymbolicZeroSweepSyntax.row.
Local Abbreviation same := ArithmeticFusedSymbolicZeroSweepSyntax.same.
Local Abbreviation motive := ArithmeticRankedOccurrenceInduction.motive.
Local Abbreviation mk := ArithmeticRankedOccurrenceInduction.Motive.
Local Ltac get H := first [exact H | exact (and_left _ _ _ H) | let T := constr:(and_right _ _ _ H) in get T].
Definition observer (p:fs) i := p (match i with 4 => 7 | 5 => 6 | _ => 0 end).
Definition premise (p:fs) := row (observer p) Zero (p 15) (p 16).
Definition setup : motive.
Proof.
 refine (mk (fun p _ _ _ _ _ _ => premise p) _ _ _ _).
 - intros; exact (ArithmeticRankedOccurrenceInduction.test_bounded ArithmeticFusedSymbolicZeroSweepSyntax.motive
     (observer p) Zero Zero (p 15) (p 16) Zero Zero).
 - intros p q d n t l g h H;unfold premise;rewrite (H 15),(H 16);apply ArithmeticFusedSymbolicZeroSweepSyntax.row_ext;intro i;apply H.
 - intros;unfold premise;rewrite ArithmeticFusedSymbolicZeroSweepSyntax.row_ren;reflexivity.
 - intros;unfold premise;rewrite ArithmeticFusedSymbolicZeroSweepSyntax.row_sub;reflexivity.
Defined.
Definition result (p:fs) n u a := And (Eq n (p 14)) (same (p 15) (p 16) u a).
Definition target : motive.
Proof.
 refine (mk (fun p _ w n u a _ => Imp (Eq w Zero) (result p n u a)) _ _ _ _).
 - intros;unfold result,same;repeat constructor.
 - intros p q d w n u a h E;unfold result;rewrite (E 14),(E 15),(E 16);reflexivity.
 - intros;reflexivity. - intros;reflexivity.
Defined.
Definition positive G b d w k x e : derives G (Le (Succ Zero) (ArithmeticOccurrenceRoutes.append b d w k x e)).
Proof.
 unfold ArithmeticOccurrenceRoutes.append,ArithmeticTableAppend.append.
 eapply (transitive G _ (ArithmeticOccurrenceRoutes.code k x e));[apply ArithmeticSuccessorDeductions.successor_monotone,zero|].
 eapply transitive;[apply ArithmeticDigitBounds.product_lower,ArithmeticDigitBounds.positive|apply ArithmeticDigitBounds.extend_left].
Defined.
Definition rules : ArithmeticOccurrenceRouteInduction.laws target setup.
Proof.
 constructor.
 - intros;apply imp_intro;apply and_intro;[apply eq_reflexivity|apply and_intro;apply eq_reflexivity].
 - intros G p d w n u a v b M D P O step;apply imp_intro.
   pose proof (imp_elim _ _ _ (under _ _ _ O) (here _ _)) as old.
   eapply and_intro;[get old|].
   eapply (ArithmeticFusedSymbolicZeroSweepSyntax.use _ (observer p) Zero (p 15)(p 16) n v b);
   [apply under;exact M|apply eq_reflexivity|].
   eapply ArithmeticFactTransport.transport;[|apply under;exact step].
   repeat first [split|exact tt|apply eq_reflexivity|get old].
 - intros G p d w n u a k x e v b M D P O step;apply imp_intro,false_elim.
   eapply imp_elim;[apply ArithmeticDiscreteOrder.successor_impossible|].
   eapply right_equality;[apply here|apply positive].
Defined.
Definition state (p:fs) z H n t l i := match i with
 | 12=>z | 13=>H | 14=>n | 15=>t | 16=>l | _=>p i end.
Theorem fixed G p q z H d m t l n u a D g h
 (route:derives G (ArithmeticOccurrenceRoutes.tables p))
 (pass:derives G (ArithmeticLiftedPassConstructors.tables (obs p)))
 (model:derives G (ArithmeticRankedRedexCases.model_at q))
 (rank:derives G (ArithmeticRankedRedexCases.entry q Zero D t l g h))
 (fund:derives G (Le d H))
 (path:derives G (ArithmeticOccurrenceRouteLive.live p z d Zero m t l n u a)):
 derives G (And (Eq n m) (same t l u a)).
Proof.
 pose (P:=state p z H m t l).
 eapply (imp_elim G (Eq Zero Zero));[|apply eq_reflexivity].
 eapply (ArithmeticOccurrenceRouteInduction.run target setup rules G P d Zero n u a);
 [exact route| |exact fund|do 3 eapply and_right;exact path].
 unfold ArithmeticOccurrenceRouteInduction.ready;change (derives G (premise P)).
 apply ArithmeticFusedSymbolicZeroSweepSyntax.build;intros K f N v b mv Z E.
 pose proof (mv _ pass) as pm;unfold ArithmeticLiftedPassConstructors.tables in pm;rewrite ArithmeticLiftedPassProgram.model_ren in pm.
 pose proof (mv _ model) as rm;unfold ArithmeticRankedRedexCases.model_at in rm;rewrite ArithmeticRankedRedexProgram.model_rename in rm.
 pose proof (mv _ rank) as rr;unfold ArithmeticRankedRedexCases.entry in rr;rewrite ArithmeticRankedRedexProgram.fact_rename in rr.
 eapply (ArithmeticFusedSymbolicZeroSweep.fixed K (ren f q) (ren f (obs p)) _ _ _ _ _ N v b);[exact rm|exact rr|exact pm|exact E].
Qed.
End ArithmeticFusedSymbolicZeroSuffix.
Print Assumptions ArithmeticFusedSymbolicZeroSuffix.fixed.

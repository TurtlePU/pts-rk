(** Realize transitivity in a source slot using the middle term scoped by
    the original rule. The two premises can use different returned tables. *)
From Stdlib Require Import List Lia.
From ManuscriptUntaggedEquality Require Import Family.
From ManuscriptUntaggedEquality Require Midpoint SmallReceiver StagePacket StagePrices ProductStep.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptSourceCoherence Require SubstituteState.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation P := StagePacket.packet.
Lemma site_at f Q Tag W R S H i :
 act f (Midpoint.sites Q Tag W R S H) i =
 Midpoint.sites (rn f Q)(rn f Tag)(rn f W)(rn f R)(rn f S)(rn f H)i.
Proof. destruct i as [|[|[|[|[|[|i]]]]]];unfold act,Midpoint.sites;cbn [nth];
 first [exact (SubstituteState.width_ren Q f)|reflexivity|destruct i;reflexivity].
Qed.
Theorem transitivity G Q O Tag W R S H z n x mid y
 (e := Midpoint.sites Q Tag W R S H)
 (old : derives G (model Q O (Succ Q))) (T : derives G (tables e))
 (rw : derives G (Le (Midpoint.fee Q) W)) (sw : derives G (Le (Midpoint.fee Q) S))
 (wide : derives G (Le S z)) (scope : derives G (fact O (Succ Q) Scope [n;mid]))
 (l : derives G (P e z n x mid)) (r : derives G (P e z n mid y)) :
 derives G (P e (SmallReceiver.budget z) n x y).
Proof.
 apply SmallReceiver.run;intros J f A K m F.
 pose proof (m _ l) as L; pose proof (m _ r) as R';rewrite StagePacket.packet_ren in L,R'.
 pose (one := SmallReceiver.retain J _ _ _ _ _ _ _ F (SmallReceiver.borrow _ _ _ _ _ _ _ _ F L)).
 pose (two := SmallReceiver.retain J _ _ _ _ _ _ _ F (SmallReceiver.borrow _ _ _ _ _ _ _ _ F R')).
 pose proof (m _ old) as orig; rewrite model_rename in orig.
 pose proof (m _ rw) as room; pose proof (m _ sw) as space;cbn [rename_formula] in room,space;
 rewrite Midpoint.fee_ren in room,space.
 pose proof (m _ scope) as M; rewrite fact_rename in M.
 pose proof (m _ T) as src; rewrite tables_ren in src.
 set (B := rn f z). pose (v := SmallReceiver.width B).
 pose (cost := ArithmeticTermTowerBounds.height_monotone 256 StagePrices.abstraction ltac:(vm_compute;lia) J B).
 eapply ProductStep.own.
 eapply (Midpoint.transitive_family J (rn f Q)(rn f O)(rn f Tag)(rn f W)(rn f R)(rn f S)(rn f H)
   v (K 1) A (Succ (SmallReceiver.raw B)) (rn f n)(rn f x)(rn f mid)(rn f y) B).
 all: first [assumption|exact (SmallReceiver.big _ _ _ _ F)|exact (m _ wide)].
Qed.
Print Assumptions transitivity.

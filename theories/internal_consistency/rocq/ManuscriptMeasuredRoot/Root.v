(** Execute the sixteen original plans from the context found inside the
    original slot. The two independent keys pay no proof-height fees. *)
From Stdlib Require Import List.
From ManuscriptMeasuredRoot Require Start Intake.
From ManuscriptMeasuredCut Require Planning Walk.
From ManuscriptFundedBoard Require Board Three.
From ManuscriptFormationGraph Require CutCodomain CutRequests CutState MeasuredRow.
From ManuscriptFormationHeight Require Depth.
From ManuscriptCutOffset Require Allocate.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticOffsetShiftProgram.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation Q:=Start.raw_width.
Local Abbreviation V':=Start.depth_width.
Lemma q_ren W c f:rn f(Q W c)=Q(rn f W)(rn f c).
Proof. apply Board.q_ren. Qed.
Lemma v_ren W c f:rn f(V' W c)=V'(rn f W)(rn f c).
Proof. apply Board.v_ren. Qed.

Theorem at_seed {G W R V H a cu hu cb hb q kind payload}(D:Intake.data G W R V H a cu hu cb hb q kind payload)
 {cap S T K}(models:derives G(Three.models(Q W cap)(V' W cap)(Board.U W)S T K))
 (room:le G V(V' W cap))(ucharge:le G hu q)(paid:le G(Intake.price q hu hb)cap)
 seed(sq:le G seed q)(ctx:derives G(fact R(Succ W)Tree[seed;cj(a 0)(a 1)])):
 derives G(MeasuredRow.pack(Q W cap)S(V' W cap)T(Intake.result a)(Intake.price q hu hb)).
Proof.
 pose(e:=Start.env_for W R cap cu hu a S T K).
 pose(v:=Start.fields e a cb hb seed).
 pose(ans:=Walk.run G true e v(Intake.price q hu hb)(Start.ambient D models)(Start.canonical D models)
  (Start.operand_room D ucharge)(Start.real D models room)
  (Start.fit D models room ucharge paid seed sq ctx)(Start.ready D models room paid seed sq ctx)).
 eapply(CutState.take _ _ _ _ _ ans);intros J f key h m written lim;rewrite MeasuredRow.ren.
 exact(MeasuredRow.put _ _ _ _ _ _ _ key h(and_left _ _ _(and_right _ _ _ written))
  (and_right _ _ _(and_right _ _ _ written))lim).
Qed.

Theorem at_tables {G W R V H a cu hu cb hb q kind payload}(D:Intake.data G W R V H a cu hu cb hb q kind payload)
 {cap S T K}(models:derives G(Three.models(Q W cap)(V' W cap)(Board.U W)S T K))
 (room:le G V(V' W cap))(ucharge:le G hu q)(paid:le G(Intake.price q hu hb)cap):
 derives G(MeasuredRow.pack(Q W cap)S(V' W cap)T(Intake.result a)(Intake.price q hu hb)).
Proof.
 pose(found:=Intake.Origin.present G W R q kind(a 0)(a 1)payload(Intake.raw D)(Intake.original D)).
 eapply(Intake.Origin.with_found _ _ _ _ _ _ _ found);intros J f seed m bound row.
 pose(d:=Intake.move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m D).
 pose proof(m _ models)as bank;unfold Three.models in bank;cbn [rename_formula]in bank;
 rewrite model_rename,Depth.model_ren,ArithmeticOffsetShiftProgram.model_rename in bank;
 cbn [rename_term]in bank;unfold Board.U in bank;rewrite !q_ren,!v_ren,!Allocate.images_ren in bank.
 pose proof(m _ room)as enough;cbn [rename_formula]in enough;rewrite v_ren in enough.
 rewrite MeasuredRow.ren,q_ren,v_ren,Intake.result_ren.
 exact(at_seed d bank enough(m _ ucharge)(m _ paid)seed bound row).
Qed.
Print Assumptions at_seed.
Print Assumptions at_tables.

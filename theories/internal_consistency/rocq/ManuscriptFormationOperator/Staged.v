(** The premise digit chooses its own original and depth models.  At the
    application we allocate a common raw checker and a fresh replay board.
    The next digit pays for the actual resulting raw and depth tables. *)
From Stdlib Require Import List Lia.
From ManuscriptFormationOperator Require Window Packet Application Tiles.
From ManuscriptFormationGraph Require CutCollect RuleGraph CutWalk.
From ManuscriptFundedBoard Require Board Three.
From ManuscriptCutOffset Require Allocate.
From ManuscriptFormationStages Require StagePrice.
From ManuscriptFundedReplay Require Dispatch.
From SourceInduction Require SourceLengths OriginalPackets.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticIteratedEnvironmentBounds ArithmeticSourceWindowBudget ArithmeticTowerSyntax ArithmeticBoundedDigits
 ArithmeticCallBounds ArithmeticExponentLaws ArithmeticMultiplicationLaws ArithmeticDigitBounds ArithmeticTermTowerBounds ArithmeticTypedSourceTreeViews ArithmeticBinaryConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation raw B R:=(model B R(Succ B)).
Local Abbreviation arg W R a q:=(fact R(Succ W)Tree[q;tj(a 0)(a 1)(a 7)(a 4)]).
Local Abbreviation child W a p:=(Packet.typed W(a 0)(a 1)(binary TPi(a 4)(a 5))p).
Local Abbreviation out z a p q:=(Packet.typed z(a 0)(a 1)(a 8)(Application.code a p q)).
Lemma store_floor G V:le G V (ArithmeticFiniteSetActions.capacity(Succ V)).
Proof.
 unfold ArithmeticFiniteSetActions.capacity.
 eapply transitive;[|apply ArithmeticCallBounds.forget_successor,ArithmeticExponentLaws.lower].
 eapply transitive;[apply ArithmeticCallBounds.forget_successor,reflexive|].
 eapply right_equality;[apply ArithmeticEquality.symmetry,ArithmeticMultiplicationLaws.successor_left|apply ArithmeticDigitBounds.extend_left].
Qed.
Local Ltac move_site m gd op operand :=
 pose proof(m _ gd)as guard;unfold RuleGraph.guard in guard;rewrite CutWalk.values_ren in guard;
 pose proof(m _ op)as prior;rewrite Packet.moved,ArithmeticBinaryConstructors.binary_rename in prior;
 pose proof(m _ operand)as arg';rewrite fact_rename in arg';cbn [rename_term map] in arg';rewrite ArithmeticTypedSourceTreeViews.tj_rename in arg'.
Theorem at_raw G W0 R0 W R z a p q (c:=Application.code a p q)
 (rest:Dispatch.remaining)(src:derives G(raw W0 R0))(dst:derives G(raw W R))(w0:le G W0 W)
 (space:le G(StagePrice.cost W c)z)(gd:derives G(RuleGraph.guard W0 R0 RuleGraph.application a))
 (op:derives G(child W a p))(operand:derives G(arg W0 R0 a q)):derives G(out z a p q).
Proof.
 eapply(Tiles.open_tables G(Board.Q W c)(Board.V W c)(Board.U W));intros J f m S H K smallS smallH tabs.
 unfold Board.U in tabs;rewrite Board.q_ren,Board.v_ren,Allocate.images_ren in tabs.
 rewrite Board.q_ren in smallS;rewrite Board.v_ren in smallH.
 pose(paid:=Tiles.ready J(rn f W)(rn f R)(rn f c)S H K tabs).
 pose(fund:=and_left _ _ _ paid). pose(fees:=and_right _ _ _ paid).
 pose(bounds:=and_right _ _ _(and_right _ _ _ fund)).
 pose(wb:=ArithmeticTermTowerBounds.increasing 1024 J(rn f W)).
 pose(wq:=transitive _ _ _ _ wb(transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 J(Board.b(rn f W)))(and_left _ _ _ bounds))).
 pose(qv:=ArithmeticTermTowerBounds.increasing 256 J(Board.Q(rn f W)(rn f c))).
 pose(wv:=transitive _ _ _ _ wq qv).
 move_site m gd op operand.
 pose proof(m _ src)as old;rewrite model_rename in old. pose proof(m _ dst)as common;rewrite model_rename in common.
 pose proof(m _ space)as bill;unfold StagePrice.cost,ArithmeticFiniteSetActions.capacity in bill;cbn [rename_formula rename_term]in bill;rewrite Board.v_ren in bill.
 pose(vz:=transitive _ _ _ _ (store_floor J(Board.V(rn f W)(rn f c)))bill).
 pose(wz:=transitive _ _ _ _ wv vz). pose(qz:=transitive _ _ _ _ qv vz).
 pose(sz:=transitive _ _ _ _ smallS(transitive _ _ _ _ (ArithmeticIteratedEnvironmentBounds.capacity_monotone _ _ _ qv)bill)).
 pose(hz:=transitive _ _ _ _ smallH bill).
 rewrite Packet.moved. fold c.
 eapply(Window.publish _ (rn f W) _ S _ H _ _ _ _ _ (and_left _ _ _ tabs)(and_left _ _ _(and_right _ _ _ tabs))wz qz sz vz hz).
 unfold c in *;rewrite Application.code_ren in *.
 exact(Window.consume J _ _ _ _ _ _ _ _ _ _ K(act f a)(rn f p)(rn f q)rest old common(m _ w0)wv fund fees
  (and_right _ _ _(and_right _ _ _ tabs))guard prior arg').
Qed.
Theorem produce G W0 R0 W z a p q (rest:Dispatch.remaining)(src:derives G(raw W0 R0))(w0:le G W0 W)
 (space:le G(StagePrice.cost W(Application.code a p q))z)(gd:derives G(RuleGraph.guard W0 R0 RuleGraph.application a))
 (op:derives G(child W a p))(operand:derives G(arg W0 R0 a q)):derives G(out z a p q).
Proof.
 eapply(OriginalPackets.at_model G W);intros J f R m _ dst;rewrite Packet.moved,Application.code_ren.
 move_site m gd op operand.
 pose proof(m _ src)as old;rewrite model_rename in old.
 pose proof(m _ space)as bill;unfold StagePrice.cost,ArithmeticFiniteSetActions.capacity in bill;
 cbn [rename_formula rename_term]in bill;rewrite Board.v_ren,Application.code_ren in bill.
 exact(at_raw J _ _ _ R _ (act f a)(rn f p)(rn f q)rest old dst(m _ w0)bill guard prior arg').
Qed.
Theorem from_gap G W0 R0 W z a p q h M b T start li lj (rest:Dispatch.remaining)
 (src:derives G(raw W0 R0))(w0:le G W0 W)(segment:derives G(ArithmeticTowerSyntax.segment h M b T))
 (gap:le G(Succ(Succ(Succ li)))lj)(last:le G(SourceLengths.index 814 start lj)h)
 (lower:derives G(ArithmeticBoundedDigits.digitF T b(SourceLengths.index 814 start li)W))
 (upper:derives G(ArithmeticBoundedDigits.digitF T b(SourceLengths.index 814 start lj)z))
 (parent:derives G(fact R0(Succ W0)Tree[Application.code a p q;RuleGraph.label RuleGraph.application a]))
 (gd:derives G(RuleGraph.guard W0 R0 RuleGraph.application a))(op:derives G(child W a p))
 (operand:derives G(arg W0 R0 a q)):derives G(out z a p q).
Proof.
 eapply produce;[exact rest|exact src|exact w0| |exact gd|exact op|exact operand].
 eapply(StagePrice.at_three _ _ _ _ _ _ _ _ _ _ _ _ segment gap last lower upper);[apply reflexive|].
 exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 0 parent)w0).
Qed.
Print Assumptions produce.
Print Assumptions from_gap.

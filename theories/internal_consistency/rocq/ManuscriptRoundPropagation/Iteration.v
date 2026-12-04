From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticOrderDeductions ArithmeticSourceModelWitnesses ArithmeticTermTowerBounds
 ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticAdditionOrder ArithmeticSuccessorDeductions ArithmeticDiscreteOrder
 ArithmeticFactTransport ArithmeticOrderDifference ArithmeticFormulaActions.
From ManuscriptArithmeticPass Require RawViews Workspace DegreeProgram.
From ManuscriptFixedPass Require Resources Allocation.
From ManuscriptDegreeDescent Require DegreeCaps.
From ManuscriptPassLabels Require CertificateLabels ZeroPass.
From PTSrk.SelfConsistency Require Import ArithmeticCallBounds ArithmeticBoundedDigitSubstitution ArithmeticBoundedDigits ArithmeticTowerRowSyntax.
From ManuscriptArithmeticTyping Require StoppedHead.
From ManuscriptRoundPropagation Require Export Edge.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term.
Local Opaque Resources.service Resources.store Room.raw Room.six Room.marks Bank.models Bank.evidence.

Local Notation l:=and_left. Local Notation r:=and_right.
Definition profile (p:env):=fields(front 6 p)(fun _=>Zero).
Definition final (e p:env) T x:=And(RoundChain.current edge_code live_code T x(e 0)e)(packet e (profile p)(e 0)x).
Definition final_code:=final(tailvars 8)(tailvars 2)(Var 0)(Var 1).
Definition limit (e:env):=Add(e 1)(tape_limit(e 1)(e 0)).
Definition result (e p:env):=locals 2(limit e)final_code(front 6 p)e.
Lemma current_sub E L T x i e f:subst_formula f(RoundChain.current E L T x i e)=
 RoundChain.current E L(subst_term f T)(subst_term f x)(subst_term f i)(mapped(subst_term f)e).
Proof. unfold RoundChain.current,intact;cbn [subst_formula];rewrite !ArithmeticBoundedDigitSubstitution.bounded_digit_subst,rows_sub,call_sub;reflexivity. Qed.
Lemma packet_sub e p i x f:subst_formula f(packet e p i x)=packet(mapped(subst_term f)e)(mapped(subst_term f)p)(subst_term f i)(subst_term f x).
Proof. unfold packet;rewrite locals_sub,map_app,front_map;reflexivity. Qed.
Lemma packet_params e p g i x (H:forall j,p j=g j):packet e p i x=packet e g i x.
Proof. unfold packet,locals;f_equal;apply call_ext;intro j;unfold mapped;rewrite H;reflexivity. Qed.
Local Opaque RoundChain.current Payload.packet.
Lemma exact_final e p T x:RoundLogic.call final_code([T;x]++front 6 p)e=final e p T x.
Proof. unfold RoundLogic.call at 1;unfold final_code,final;cbn [subst_formula];rewrite current_sub,packet_sub.
 apply (f_equal2 And);[reflexivity|apply packet_params;intros [|[|[|[|[|[|j]]]]]];reflexivity].
Qed.
Lemma result_ren e p f:rename_formula f(result e p)=result(mapped(rn f)e)(mapped(rn f)p).
Proof. unfold result;rewrite locals_ren,front_map;reflexivity. Qed.
Local Transparent RoundChain.current.
Local Opaque locals final_code.
Definition write G e p T x (C:derives G(RoundChain.current edge_code live_code T x(e 0)e))(P:derives G(packet e (profile p)(e 0)x)):derives G(result e p).
Proof. unfold result;apply(introduce G 2 (limit e) final_code (front 6 p)e (fields[T;x]Var)).
 - intros [|[|j]] hj;try lia.
   + eapply transitive;[apply ArithmeticCallBounds.forget_successor;exact(l _ _ _ (l _ _ _ (r _ _ _ C)))|apply ArithmeticDigitBounds.extend_left].
   + eapply transitive;[exact(l _ _ _ C)|apply ArithmeticAdditionCancellation.extend_right].
 - change(derives G(RoundLogic.call final_code([T;x]++front 6 p)e));rewrite exact_final;exact(and_intro _ _ _ C P).
Qed.
Theorem on_tape (preserve:Actions.preserve_positive)(lower:Actions.lower_peak) G e p T x
 (F:derives G(Site.setup e p))(W:derives G(intact edge_code T(e 1)(e 2)(e 0)x e))(B:derives G(Le(e 2)(e 1)))
 (P:derives G(packet e p Zero(e 2))):derives G(packet e p(e 0)x).
Proof. rewrite <-Payload.exact_code. eapply(TapeFold.run _ Site.frame Payload.code _ _ _ _ Payload.small (Edge.rule preserve lower));
 [rewrite Site.frame_exact;exact F|exact W|exact B|rewrite Payload.exact_code;exact P]. Qed.
Theorem from_run (preserve:Actions.preserve_positive)(lower:Actions.lower_peak) G e p
 (F:derives G(Site.setup e p))(B:derives G(Le(e 2)(e 1)))(P:derives G(packet e (profile p) Zero(e 2)))
 (tape:derives G(RoundChain.state edge_code live_code(e 0)e)):derives G(result e p).
Proof.
 eapply(RoundChain.read_state _ _ _ _ _ _ tape);intros J f m T x C;rewrite result_ren.
 pose proof(m _ F)as fr;rewrite Site.setup_ren in fr. pose proof(m _ P)as seed;rewrite packet_ren in seed.
 apply(write _ _ _ T x C);eapply(on_tape preserve lower);[exact fr|exact(l _ _ _ (r _ _ _ C))|exact(m _ B)|].
 erewrite (packet_params _ (profile(mapped(rn f)p))(mapped(rn f)(profile p))) by (intros [|[|[|[|[|[|j]]]]]];reflexivity);exact seed.
Qed.
Definition open_final G e p Z (P:derives G(result e p))
 (consume:forall J f,ArithmeticSourceModelWitnesses.extends G J f->forall T x,derives J(final(mapped(rn f)e)(mapped(rn f)p)T x)->derives J(rename_formula f Z)):
 derives G Z.
Proof. eapply(eliminate _ 2 _ final_code _ _ _ P);intros J f m a B H;rewrite front_map in H.
 change(derives J(RoundLogic.call final_code([a 0;a 1]++front 6(mapped(rn f)p))(mapped(rn f)e))) in H;rewrite exact_final in H;exact(consume _ _ m _ _ H).
Qed.
Definition read_terminal G e p x Z (P:derives G(packet e p(e 0)x))
 (consume:forall J f,ArithmeticSourceModelWitnesses.extends G J f->forall a,let b:=offset 9 a in
 derives J(Eq(rn f x)(record_code a))->derives J(selected(mapped(rn f)e)(rn f(e 0))(a 6))->
 derives J(fits b(a 6))->derives J(Bank.models b)->derives J(Bank.evidence(mapped(rn f)p)b(a 8)(a 2)(a 3)Zero)->
 derives J(StoppedHead.stopped(b 2)(b 3)(a 2))->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(Payload.read _ _ _ _ _ _ P);intros J f m a A.
 pose(rest:=r _ _ _ (r _ _ _ (r _ _ _ A))). pose(end0:=Payload.finish _ _ _ (l _ _ _ rest)).
 pose(M:=l _ _ _ (r _ _ _ (r _ _ _ rest))). pose(E:=Actions.shift_peak _ _ _ _ _ _ _ _ end0 (r _ _ _ (r _ _ _ (r _ _ _ rest)))).
 exact(consume _ _ m a (l _ _ _ A)(l _ _ _ (r _ _ _ A))(l _ _ _ (r _ _ _ rest)) M E (Bank.stopped _ _ _ _ _ _ M E)).
Qed.
Print Assumptions on_tape.
Print Assumptions from_run.
Print Assumptions read_terminal.


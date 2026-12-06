From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticOrderDeductions ArithmeticSourceModelWitnesses ArithmeticTermTowerBounds
 ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticAdditionOrder ArithmeticSuccessorDeductions ArithmeticDiscreteOrder
 ArithmeticFactTransport ArithmeticOrderDifference ArithmeticFormulaActions.
From ManuscriptArithmeticPass Require RawViews Workspace DegreeProgram.
From ManuscriptFixedPass Require Resources Allocation.
From ManuscriptDegreeDescent Require DegreeCaps.
From ManuscriptPassLabels Require CertificateLabels ZeroPass.
From PTSrk.SelfConsistency Require Import ArithmeticModelCarrier ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticTypedSourceTreeViews
 ArithmeticHornModelSubstitution ArithmeticCallSyntax ArithmeticLocalAssignments StructuralCodes ArithmeticBinaryConstructors.
From ManuscriptArithmeticTyping Require HeadFacts TypingProgram.
From ManuscriptPassSize Require RankWindow.
From ManuscriptPassRounds Require RoundSource.
From ManuscriptRoundPropagation Require Import EntryRun.
From ManuscriptSeedEntry Require OpenState Slot.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term.
Local Opaque Resources.service Resources.store Room.raw Room.six Room.marks Bank.models Bank.evidence.

Local Notation l:=and_left. Local Notation r:=and_right.
(** c, previous digit, open subject and labels, tower height, maximum, radix,
    encoded tower, first round position. *)
Definition request (e:env) R:=RoundRun.job(Succ(e 0))Zero(e 1)R(Succ Zero)(e 2)(e 3)(e 4)(e 5)(e 6)(e 7)(e 8).
Definition round (e:env) R:=Iteration.result(RoundRun.params(request e R))(OpenState.params(e 0)).
Definition code:=round(tailvars 1)(Var 0).
Definition result (e:env):=locals 1(Supply.price(e 1))code[]e.
Lemma result_ren e f:rename_formula f(result e)=result(mapped(rn f)e).
Proof. unfold result;rewrite locals_ren;reflexivity. Qed.
Lemma mapped_params j f i:mapped(subst_term f)(RoundRun.params j)i=RoundRun.params(RoundRun.map_request(subst_term f)j)i.
Proof. intros;destruct i as [|[|[|[|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]]]]];try reflexivity;
 unfold mapped,RoundRun.params;cbn [fields];rewrite record_sub;reflexivity. Qed.
Lemma profile_sub c f i:subst_term f(OpenState.params c i)=OpenState.params(subst_term f c)i.
Proof. destruct i as [|[|[|[|[|[|j]]]]]];try reflexivity;destruct j;reflexivity. Qed.
Local Opaque Iteration.final_code.
Lemma exact_code e R:RoundLogic.call code[R]e=round e R.
Proof.
 unfold RoundLogic.call at 1;unfold code,round,Iteration.result;rewrite locals_sub,front_map.
 unfold Iteration.limit,tape_limit;cbn [subst_term];rewrite <-!(mapped_params (request(tailvars 1)(Var 0)) (fields[R]e)) || idtac.
 change (locals 2 (Iteration.limit(params(request e R))) Iteration.final_code
 (front 6(mapped(subst_term(fields[R]e))(OpenState.params((tailvars 1)0))))
 (mapped(subst_term(fields[R]e))(params(request(tailvars 1)(Var 0))))=Iteration.result(params(request e R))(OpenState.params(e 0))).
 unfold Iteration.result;unfold front at 1 2;rewrite(map_ext _ _ (fun j=>profile_sub ((tailvars 1)0)(fields[R]e)j)).
 generalize Iteration.final_code;intro A;unfold locals;f_equal;apply call_ext;intro j;exact(f_equal _ (mapped_params _ _ j)).
Qed.
Definition store G e R (B:derives G(Le R(Supply.price(e 1))))(S:derives G(round e R)):derives G(result e).
Proof. unfold result;apply(introduce _ 1 _ code []e (fun _=>R));[intros;exact B|].
 change(derives G(RoundLogic.call code[R]e));rewrite exact_code;exact S. Qed.
Definition use G e Z (P:derives G(result e))
 (consume:forall J f,ArithmeticSourceModelWitnesses.extends G J f->forall R,derives J(Le R(Supply.price(rn f(e 1))))->
 derives J(round(mapped(rn f)e)R)->derives J(rename_formula f Z)):derives G Z.
Proof. eapply(eliminate _ 1 _ code []e _ P);intros J f m a B H.
 change(derives J(RoundLogic.call code[a 0](mapped(rn f)e))) in H;rewrite exact_code in H;exact(consume _ _ m _ (B 0 ltac:(lia))H). Qed.
Definition inputs c pv s h ht M b T first:=fields[c;pv;OpenState.term s;OpenState.term h;ht;M;b;T;first](fun _=>Zero).
Lemma result_ext e g (H:forall j,e j=g j):result e=result g.
Proof. unfold result;rewrite H;generalize code;intro A;unfold locals;f_equal;apply call_ext;intro j;unfold mapped;rewrite H;reflexivity. Qed.
Lemma inputs_at c pv s h ht M b T start l0 f j:
 mapped(rn f)(inputs c pv s h ht M b T(RoundSource.start_position start l0))j=
 inputs(rn f c)(rn f pv)(rn f s)(rn f h)(rn f ht)(rn f M)(rn f b)(rn f T)(RoundSource.start_position(rn f start)(rn f l0))j.
Proof. destruct j as [|[|[|[|[|[|[|[|[|j]]]]]]]]];try reflexivity;apply OpenState.term_ren. Qed.
Lemma frame_ren W R p c t l0 h M b T start v f:rename_formula f(RankWindow.input W R p c t l0 h M b T start v)=
 RankWindow.input(rn f W)(rn f R)(rn f p)(rn f c)(rn f t)(rn f l0)(rn f h)(rn f M)(rn f b)(rn f T)(rn f start)(rn f v).
Proof. unfold RankWindow.input;cbn [rename_formula];rewrite model_rename,ArithmeticTypedSourceTreeViews.root_point_rename,RankWindow.fields_ren;reflexivity. Qed.
Definition at_bank (hold:Actions.preserve_positive)(lower:Actions.lower_peak)
 G W R0 check c t l0 ht M b T start v pre pv q s h a
 (F:derives G(RankWindow.input W R0 check c t l0 ht M b T start v))
 (D:derives G(ArithmeticBoundedDigits.digitF T b pre pv))(before:derives G(Le pre(RoundSource.start_position start l0)))
 (B:Bank.small G a pv)(M0:derives G(OpenState.state a q s h c)):
 derives G(result(fields[c;pv;s;h;ht;M;b;T;RoundSource.start_position start l0](fun _=>Zero))).
Proof.
 pose(p:=OpenState.params c);pose(e:=fields[c;pv;s;h;ht;M;b;T;RoundSource.start_position start l0](fun _=>Zero)).
 eapply(Supply.open_one Supply.raw G pv Zero Zero);intros J f m R bound raw;rewrite result_ren.
 apply(store _ (mapped(rn f)e) R bound).
 pose proof(m _ F)as funded;rewrite frame_ren in funded. pose proof(m _ D)as digit;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename in digit.
 pose(bm:=l _ _ _ M0);pose(ev:=l _ _ _ (r _ _ _ M0));pose(sc:=r _ _ _ (r _ _ _ M0)).
 pose(cw:=transitive _ _ _ _ (Workspace.field _ _ _ _ _ 3 (r _ _ _ ev))(B 6 ltac:(lia))).
 pose(old:=l _ _ _ bm).
 pose(subj:=m _ (l _ _ _ sc));pose(label:=m _ (r _ _ _ sc)).
 pose proof(m _ old)as old';rewrite Allocation.old_ren in old'.
 pose proof(m _ bm)as models;rewrite Actions.models_ren in models.
 pose proof(m _ ev)as rows;rewrite Actions.evidence_ren in rows.
 pose proof(m _ (l _ _ _ sc))as sx;rewrite fact_rename in sx.
 pose proof(m _ (r _ _ _ sc))as sy;rewrite fact_rename in sy.
 unfold round;apply(EntryRun.previously_funded hold lower _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R _ _ (OpenState.params(rn f c))(mapped(rn f)a)(rn f q) funded digit).
 - exact(m _ before).
 - apply reflexive.
 - exact(m _ cw).
 - exact raw.
 - exact(ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (m _ (B 0 ltac:(lia)))old' raw sx).
 - exact(ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (m _ (B 0 ltac:(lia)))old' raw sy).
 - intros j hj;exact(m _ (B j hj)).
 - exact models.
 - exact rows.
 - apply eq_reflexivity.
Qed.
Theorem from_open (hold:Actions.preserve_positive)(lower:Actions.lower_peak)
 G W R0 check c t l0 ht M b T start v pre pv cert s h
 (F:derives G(RankWindow.input W R0 check c t l0 ht M b T start v))
 (D:derives G(ArithmeticBoundedDigits.digitF T b pre pv))(before:derives G(Le pre(RoundSource.start_position start l0)))
 (P:derives G(OpenState.packet pv cert s h c)):
 derives G(result(inputs c pv s h ht M b T(RoundSource.start_position start l0))).
Proof.
 eapply(OpenState.use _ _ _ _ _ _ _ P);intros J f m a B E;rewrite result_ren.
 pose proof(m _ F)as fr;rewrite frame_ren in fr. pose proof(m _ D)as d;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename in d.
 rewrite(result_ext _ _ (inputs_at c pv s h ht M b T start l0 f)).
 exact(at_bank hold lower _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a fr d (m _ before) B E).
Qed.
Print Assumptions from_open.
Print Assumptions use.


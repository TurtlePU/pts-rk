(** Fixed-syntax bounded readback in the tower model of an arbitrary EA
    structure. Registers in [matrix] are c,D,n. The assignment at the root
    of the diagram is the zero word. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lia.
From Hw Require Import Syntax Theories Hilbert HSetSemantics ArithmeticGraphs TraceFormulas
 SuperexponentialCut EAInterpretation HInterpretation RelationalInterpretation FullNATInterpretation
 EARelationalSemantics EARelationalModelLaws EARelationalValueHelpers EANativeOrder EANativeEvalTactics
 EANativeCodingSyntax EANativeFieldSemantics EANativeTowerSemantics EANativeTower EAAckermannNumerals
 EAAckermannModelCarrier EAAckermannModel EAAckermannBoundedAgreement EAAckermannCutModels
 EAAckermannInterpretationSyntax EAAckermannInterpretation EAAckermannOrdinalModel
 EASumSemantics SumRelationalSemantics EACutSumSemantics EAPredicateCut EAPredicateFinitePrefix
 HFiniteMarginSemantics HRelationalSemantics EAModelCompleteness.
From FiniteReflection Require Reading Inference.
From ModelTruth Require Assignment.
Unset Implicit Arguments.

Fixpoint guard g := match g with
 | Reading.leaf p=>p | Reading.fork a b=>And(guard a)(guard b)
 | Reading.bind a=>All(guard a) end.
Lemma genuine M (classic:h_classical) (model:hr_model M) g (auth:Inference.genuine g):
 forall rho,er_formula_denote M rho(guard g).
Proof.
 induction g;intro rho.
 - destruct auth as [tag ax];exact(hr_axiom_sound M classic model tag a ax rho).
 - apply (proj2(er_and_denote M classic _ _ _));split;[apply IHg1|apply IHg2];apply auth.
 - intro x;apply IHg,auth.
Qed.
Lemma genuine_language g (auth:Inference.genuine g):formula_wf TH(guard g)=true.
Proof.
 induction g;cbn [guard And formula_wf].
 - destruct auth as [tag ax];exact(@accepted_axiom_language _ _ _ ax).
 - now rewrite (IHg1(proj1 auth)),(IHg2(proj2 auth)).
 - apply IHg,auth.
Qed.

Definition read p:=eai_formula (Var 0)(Var 1)(Var 2)(Var 1)(Var 1)(fun _=>zero)p.
Definition matrix g p:=And(tower_formula (Var 0)(Var 1)(Var 2)(Var 1))
 (And(field_formula (Var 0)(Var 1)zero(Var 1))(And(read(guard g))(Not(read p)))).
Definition code_bound:=exp2(mul(Var 0)(succ(Var 1))).
Definition denial g p:=Ex(Ex(bounded_exists code_bound (matrix g p))).
Lemma read_small p:delta0b TEA(read p)=true.
Proof. apply eai_formula_delta0;reflexivity. Qed.
Lemma term_slots t : forall d,Assignment.term_slots t<=d -> scoped_term d t=true.
Proof.
 induction t;intros d ok;cbn [scoped_term Assignment.term_slots] in *;try reflexivity.
 - apply Nat.ltb_lt;lia.
 - now apply IHt.
 - rewrite IHt1,IHt2;auto;lia.
Qed.
Lemma slots q : forall d,Assignment.slots q<=d -> scoped d q=true.
Proof.
 induction q;intros d ok;cbn [scoped Assignment.slots] in *;
 repeat rewrite andb_true_iff;repeat split;first [apply term_slots;lia|apply IHq1;lia|apply IHq2;lia|apply IHq;lia].
Qed.
Lemma formed g p : delta0b TEA(matrix g p)=true /\ closed(denial g p)=true.
Proof.
 assert(small:forall q,scoped 3(read q)=true).
 { intro q;apply(eai_formula_scoped q (Assignment.slots q));try reflexivity;now apply slots. }
 split.
 - unfold matrix;apply eai_and_delta0;[apply delta0b_correct;split;[apply tower_formula_language|apply tower_formula_bounded];reflexivity|].
   apply eai_and_delta0;[apply field_formula_delta0;reflexivity|].
   apply eai_and_delta0;[apply read_small|]. apply delta0b_correct.
   destruct(proj1(delta0b_correct _ _)(read_small p)) as [wf bd];split;[exact wf|now constructor].
 - change(scoped 2(bounded_exists code_bound(matrix g p))=true).
   apply bounded_exists_scoped;[reflexivity|].
   unfold matrix,And;cbn [scoped];rewrite !small,tower_formula_scoped,field_formula_scoped;reflexivity.
Qed.

Lemma closed_value M (A:er_algebra M) p (sc:closed p=true) rho tau :
 er_formula_denote M rho p <-> er_formula_denote M tau p.
Proof.
 assert(fixed:subst(fun _=>zero)p=p).
 { transitivity(subst Var p);[apply(subst_ext_scoped 0);[intros;lia|exact sc]|apply subst_id]. }
 destruct(er_zero_total M A)as [z hz].
 assert(same:forall v,er_formula_denote M v p <-> er_formula_denote M(fun _=>z)p).
 { intro v;rewrite <-fixed at 1;apply (er_formula_denote_subst M A);intros;exact hz. }
 rewrite(same rho),(same tau);reflexivity.
Qed.

Section Window.
Context (M:ea_rel_structure)(classic:h_classical)(hm:er_model M).
Let A:=er_model_algebra M hm.
Local Abbreviation cut:=(eas_domain M superexp_cut_template).

(** Fix the precise height before choosing any code: n is the successor
    of x+margin in the object model. All components can be nonstandard. *)
Theorem window x margin (inside:cut x) :
 exists l n D c (z:eah_carrier M D),
 eaa_index_span M margin x l /\ er_successor M l n /\
 er_zero M(eah_value M D z) /\ ean_field M c D(eah_value M D z)D /\
 ent_tower_trace M c D n D /\
 forall i,er_order M i x -> exists a:eah_carrier M D,
 EAAckermannOrdinalTrace.eao_ordinal M i(eah_value M D a) /\
 er_formula_denote (eah_structure M c D n D D z)(fun _=>a)(h_nat_minus_template margin).
Proof.
 destruct(eacm_span_exists M hm margin x) as [l span].
 destruct(er_unary_total M A 0 l)as [n sn].
 pose proof(eacm_cut_successor M classic hm l n sn(eacm_span_cut M classic hm margin x l span inside)) as cn.
 destruct(proj1(eacm_cut_native M classic hm n)cn)as [D [c [trace [z [hz head]]]]].
 assert(pos:~er_zero M n)by(intro neg;exact(ean_successor_strict M classic hm l n sn(ean_zero_le M classic hm n l neg))).
 pose proof(eaa_zero_below_tower M classic hm c D n D z D hz head trace pos)as fits.
 set(base:=exist _ z fits:eah_carrier M D).
 exists l,n,D,c,base;split;[exact span|split;[exact sn|split;[exact hz|split;[exact head|split;[exact trace|]]]]].
 intros i ix;destruct(eacm_span_exists M hm margin i)as [j ij].
 apply(eao_tower_margin_exists M classic hm c D n D D base hz head trace margin i j ij).
 intro nj;apply(ean_successor_strict M classic hm l n sn).
 exact(ean_order_transitive M classic hm n j l nj(eacm_span_monotone M classic hm margin i x j l ij span ix)).
Qed.

Theorem write_denial g p rho n D c (z:eah_carrier M D)
 (hz:er_zero M(eah_value M D z))(head:ean_field M c D(eah_value M D z)D)
 (trace:ent_tower_trace M c D n D)(auth:Inference.genuine g)(wf:formula_wf TH p=true)
 (bad:~er_formula_denote (eah_structure M c D n D D z)(fun _=>z)p) :
 er_formula_denote M rho(denial g p).
Proof.
 unfold denial;apply(proj2(er_ex_denote M classic _ _));exists n.
 apply(proj2(er_ex_denote M classic _ _));exists D.
 set(tau:=er_extend M D(er_extend M n rho)).
 destruct(er_term_total M A tau code_bound)as [fee paid].
 apply(proj2(enc_bounded_exists_denote M classic A tau code_bound _ fee paid));exists c;split.
 - eapply(ent_tower_trace_code_bound M classic hm (er_extend M c tau) (Var 0)(Var 1)(Var 2)(Var 1)c D n D fee);
   try exact trace;try apply (er_var_eval M A).
   exact(proj2(enc_term_lift M tau code_bound c fee)paid).
 - set(env:=er_extend M c tau).
   assert(eqread:forall q,formula_wf TH q=true -> er_formula_denote M env(read q) <->
      er_formula_denote (eah_structure M c D n D D z)(fun _=>z) q).
   { intros q w;apply(eai_formula_denote M classic hm c D n D D z q w);
       try (apply er_var_eval,A);intro;exact hz. }
   unfold matrix;rewrite !(er_and_denote M classic);split.
   + apply(proj2(ent_tower_trace_denote M classic A env (Var 0)(Var 1)(Var 2)(Var 1)c D n D
       (er_var_eval M A _ 0)(er_var_eval M A _ 1)(er_var_eval M A _ 2)(er_var_eval M A _ 1))),trace.
   + split.
     * exact(proj2(ean_field_denote M classic A env (Var 0)(Var 1)zero(Var 1)c D(eah_value M D z)D
          (er_var_eval M A _ 0)(er_var_eval M A _ 1)hz(er_var_eval M A _ 1)) head).
     * split;[apply(proj2(eqread _ (genuine_language g auth))),genuine;
          [exact classic|exact(eah_tower_model M classic hm c D n D D z hz head trace)|exact auth]|].
       intro yes;exact(bad(proj1(eqread p wf)yes)).
Qed.
End Window.

Theorem from_tuple M (classic:h_classical)(hm:er_model M) margin arity q
 (bd:bounded q)(wf:formula_wf TPred q=true)(sc:scoped arity q=true)
 (cls:closed(hfm_prefix arity q)=true) x (inside:eas_domain M superexp_cut_template x)
 parameters (below:forall i,i<arity->er_order M(parameters i)x)
 (bad:~sum_rel_denote M (eas_domain M superexp_cut_template) parameters q):
 exists l n D c (z:eah_carrier M D),
 eaa_index_span M margin x l /\ er_successor M l n /\
 er_zero M(eah_value M D z) /\ ean_field M c D(eah_value M D z)D /\
 ent_tower_trace M c D n D /\
 ~er_formula_denote (eah_structure M c D n D D z)(fun _=>z)
     (full_nat_translation margin(hfm_prefix arity q)).
Proof.
 destruct(window M classic hm x margin inside)as(l & n & D & c & z & span & sn & hz & head & trace & names).
 exists l,n,D,c,z;split;[exact span|split;[exact sn|split;[exact hz|split;[exact head|split;[exact trace|]]]]].
 destruct(eacm_finite_selection _ z _ arity ltac:(intros i fit;apply names,below,fit)) as [tau related].
 pose(H:=eah_structure M c D n D D z).
 pose(model:=eah_tower_model M classic hm c D n D D z hz head trace).
 intro yes;apply bad.
 apply (proj2(epn_bounded_absolute M (eas_domain M superexp_cut_template) q
   (fun i j ij hin=>eas_superexp_downward M classic hm i j hin ij) bd wf arity parameters sc
   (fun i fit=>eas_superexp_downward M classic hm (parameters i)x inside (below i fit)))).
 apply(proj2(eob_bounded_agreement M classic hm c D n D D z hz head trace margin q bd wf arity parameters tau sc related)).
 apply(eapf_translated_closed_prefix H (hr_algebra H model)(full_nat_interpretation margin) arity q tau
     (h_nat_minus_template_scoped margin)).
 - intro sigma;apply(proj1(closed_value H (hr_algebra H model) _
       (full_nat_translation_scoped margin 0 _ cls)(fun _=>z)sigma)),yes.
 - intros i fit;exact(proj2(related i fit)).
Qed.

Theorem transport (classic:h_classical) g (auth:Inference.genuine g) margin phi
 (accept:pi1_pred_sentenceb phi=true):
 Provable TEA(Imp(Not(ea_superexp_translation phi))(denial g(full_nat_translation margin phi))).
Proof.
 pose proof accept as tests;unfold pi1_pred_sentenceb in tests;repeat rewrite andb_true_iff in tests.
 destruct tests as [[wf cls] _]. set(target:=full_nat_translation margin phi).
 destruct(formed g target)as [small scope].
 apply(@ea_model_semantic_completeness classic).
 - change (formula_wf TEA(ea_superexp_translation phi) && formula_wf TEA(denial g target)=true).
   rewrite ea_superexp_translation_language by exact wf.
   change (formula_wf TEA (bounded_exists code_bound(matrix g target))=true).
   apply bounded_exists_language;[reflexivity|exact(proj1(proj1(delta0b_correct _ _)small))].
 - change(scoped 0(ea_superexp_translation phi) && closed(denial g target)=true).
   now rewrite ea_superexp_translation_scoped,scope.
 - intros M hm rho no;pose(A:=er_model_algebra M hm).
   assert(counter:~sum_rel_denote M(eas_domain M superexp_cut_template)rho phi).
   { intro yes;apply no,(proj2(eas_interpretation_denote M A superexp_cut_template phi
       (superexp_cut_formula_scoped 1(Var 0)eq_refl)wf rho)),yes. }
   destruct(hfm_accepted_decompose phi accept) as (arity & q & pos & eqn & bd & wq & sq).
   rewrite eqn in counter,cls. destruct(eapf_prefix_counterexample M classic _ _ _ _ counter)
      as [parameters [cut bad]].
   destruct(eacm_finite_cut_bound M classic hm arity parameters cut)as [x [inside below]].
   destruct(from_tuple M classic hm margin arity q bd wq sq cls x inside parameters below bad)
      as (l & n & D & c & z & span & sn & hz & head & trace & fail).
   apply(write_denial M classic hm g target rho n D c z hz head trace auth (full_nat_translation_language margin phi wf)).
   unfold target;now rewrite eqn.
Qed.
Print Assumptions formed.
Print Assumptions window.
Print Assumptions from_tuple.
Print Assumptions transport.

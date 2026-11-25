(** Structural renaming of the independent resource analysis.
    Context entries retain order and multiplicity. Original annotated rename
    transforms lambda annotations as well as bodies; analysis still does not
    inspect annotations. No acceptance, native typing or target graph is a
    premise. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From PTSrk.SelfConsistency Require Import StructuralCodes CodeSubstitution
  ResourceTyping ResourceTypingExpression ResourceTypingAnalysis.
Import ListNotations.

Module ResourceAnalysisShift.
Import ResourceTyping.ResourceTyping ResourceTypingExpression.ResourceTypingExpression
  ResourceTypingAnalysis.ResourceTypingAnalysis.

Definition map_context (rho:nat->nat)(G:context) : context :=
  map(fun p=>(rho(fst p),snd p))G.
Definition map_result (rho:nat->nat)(r:result) : result :=
  let '(G,A,e):=r in (map_context rho G,A,e).
Definition map_arguments (rho:nat->nat)(r:context*CheckerComparisons.CheckerComparisons.Expr) :=
  let '(G,e):=r in (map_context rho G,e).

Lemma map_context_app rho G D :
  map_context rho(G++D)=map_context rho G++map_context rho D.
Proof. apply map_app. Qed.
Lemma bound_lift rho G : bound(map_context(lift_renaming rho)G)=bound G.
Proof.
  induction G as[|[i A]G IH];[reflexivity|].
  unfold map_context in IH;destruct i;cbn[map_context map fst snd lift_renaming bound];now rewrite IH.
Qed.
Lemma outer_lift rho G :
  outer(map_context(lift_renaming rho)G)=map_context rho(outer G).
Proof.
  induction G as[|[i A]G IH];[reflexivity|].
  unfold map_context in IH;destruct i;cbn[map_context map fst snd lift_renaming outer];now rewrite IH.
Qed.
Lemma weak_numbers n m (rho:nat->nat)(f:Fin n->Fin m) :
  (forall i,fin_number(f i)=rho(fin_number i)) ->
  forall i,fin_number(weak f i)=lift_renaming rho(fin_number i).
Proof.
  intros H i;dependent elimination i;
    cbn[weak fin_match fin_number lift_renaming];[reflexivity|now rewrite H].
Qed.

Lemma analyse_args_map rho (f g:code->option result) :
  (forall d,g d=option_map(map_result rho)(f d)) -> forall As ds,
  analyse_args g As ds=option_map(map_arguments rho)(analyse_args f As ds).
Proof.
  intro H;fix IH 1;intros As ds.
  destruct As as[t|h fields].
  - destruct t;try reflexivity;destruct ds as[t|h a];[destruct t;reflexivity|reflexivity].
  - destruct h as[t|h a];[destruct t;try reflexivity|reflexivity].
    destruct fields as[t|A As];[reflexivity|].
    destruct ds as[t|h fields];[reflexivity|].
    destruct h as[t|h a];[destruct t;try reflexivity|reflexivity].
    destruct fields as[t|d ds];[reflexivity|].
    cbn[analyse_args];rewrite H,IH.
    destruct(f d)as[[[G T]e]|],(analyse_args f As ds)as[[D es]|];
      cbn[option_map map_result map_arguments];try reflexivity.
    now rewrite map_context_app.
Qed.

Theorem analyse_rename selected n(M:Term nat n) :
  forall m rho (f:Fin n->Fin m),
  (forall i,fin_number(f i)=rho(fin_number i)) -> forall d,
  analyse selected(rename f M)d=option_map(map_result rho)(analyse selected M d).
Proof.
  induction M as[n r|n D IHD B IHB|n i|n ann IHann body IHbody|n f IHf u IHu];
    intros m rho xi Hxi d.
  - destruct d as[t|h a];[destruct t;reflexivity|reflexivity].
  - reflexivity.
  - destruct d as[t|h A];[reflexivity|].
    destruct h as[t|h a];[destruct t;try reflexivity|reflexivity].
    cbn[rename analyse option_map map_result map_context map fst snd];now rewrite Hxi.
  - destruct d as[t|h db];[reflexivity|].
    destruct h as[t|h a];[destruct t;try reflexivity|reflexivity].
    cbn[rename analyse];rewrite(IHbody _ (lift_renaming rho)(weak xi)(weak_numbers _ _ _ _ Hxi)).
    destruct(analyse selected body db)as[[[G A]e]|];
      cbn[option_map map_result];[now rewrite bound_lift,outer_lift|reflexivity].
  - destruct d as[t|h fields];[reflexivity|].
    destruct h as[t|h a];[destruct t;try reflexivity|reflexivity].
    destruct fields as[t|df ds];[reflexivity|].
    cbn[rename analyse];rewrite(IHf _ rho xi Hxi).
    destruct(analyse selected f df)as[[[G T]e]|];[|reflexivity].
    cbn[option_map map_result].
    destruct T as[t|h fields];[destruct t;reflexivity|].
    destruct h as[t|h a];[destruct t;try reflexivity|reflexivity].
    destruct fields as[t|As B];[reflexivity|].
    rewrite(analyse_args_map rho _ _(IHu _ rho xi Hxi)).
    destruct(analyse_args(analyse selected u)As ds)as[[D es]|];
      cbn[option_map map_result map_arguments];[now rewrite map_context_app|reflexivity].
Qed.

Fixpoint shift_index (cutoff i:nat) : nat :=
  match cutoff,i with
  |0,_=>S i
  |S k,0=>0
  |S k,S j=>S(shift_index k j)
  end.
Definition shift_context k := map_context(shift_index k).
Definition shift_term k n (M:Term nat(k+n)) : Term nat(S k+n) :=
  rename(@Context.wr k n)M.

Lemma shift_index_formula k i :
  shift_index k i=if Nat.ltb i k then i else S i.
Proof. revert i;induction k;intros[|i];simpl;auto;change(S(shift_index k i)=(if i <? k then S i else S(S i)));rewrite IHk;destruct(i <? k);reflexivity. Qed.
Lemma shift_index_injective k i j : shift_index k i=shift_index k j -> i=j.
Proof.
  revert i j;induction k;intros[|i][|j];cbn[shift_index];
    intro H;try discriminate;try reflexivity;injection H as H;f_equal;auto.
Qed.
Lemma shift_index_lift k i : shift_index(S k)i=lift_renaming(shift_index k)i.
Proof. destruct i;reflexivity. Qed.
Lemma wr_numbers k n (i:Fin(k+n)) :
  fin_number(@Context.wr k n i)=shift_index k(fin_number i).
Proof.
  induction k;[reflexivity|].
  dependent elimination i;cbn[Context.wr fin_match fin_number shift_index];[reflexivity|now rewrite IHk].
Qed.
Lemma shift_context_bound k G : bound(shift_context(S k)G)=bound G.
Proof.
  unfold shift_context;rewrite <-(bound_lift(shift_index k)G);f_equal.
Qed.
Lemma shift_context_outer k G :
  outer(shift_context(S k)G)=shift_context k(outer G).
Proof.
  unfold shift_context;rewrite <-(outer_lift(shift_index k)G);f_equal.
Qed.
Lemma map_context_injective rho :
  (forall i j,rho i=rho j->i=j) -> forall G D,
  map_context rho G=map_context rho D -> G=D.
Proof.
  intros Hr G;induction G as[|[i A]G IH];intros[|[j B]D]H;try discriminate;[reflexivity|].
  cbn[map_context map fst snd]in H;injection H as Hij HAB HGD.
  apply Hr in Hij;subst j B;f_equal;now apply IH.
Qed.
Lemma shift_context_injective k G D : shift_context k G=shift_context k D -> G=D.
Proof. apply map_context_injective,shift_index_injective. Qed.
Lemma shift_context_zero G : shift_context 0 G=shifted G.
Proof. reflexivity. Qed.
Lemma shift_term_zero n(M:Term nat n) : shift_term 0 n M=shift M.
Proof. reflexivity. Qed.
Lemma shift_context_zero_bound G : bound(shift_context 0 G)=rnil.
Proof. induction G as[|[i A]G IH];[reflexivity|exact IH]. Qed.
Lemma shift_context_zero_outer G : outer(shift_context 0 G)=G.
Proof. induction G as[|[i A]G IH];[reflexivity|change((i,A)::outer(shift_context 0 G)=(i,A)::G);now rewrite IH]. Qed.

Theorem analyse_shift selected k n(M:Term nat(k+n))d :
  analyse selected(shift_term k n M)d=
  option_map(map_result(shift_index k))(analyse selected M d).
Proof. apply analyse_rename,wr_numbers. Qed.
Theorem arguments_shift selected k n(u:Term nat(k+n))As ds :
  analyse_args(analyse selected(shift_term k n u))As ds=
  option_map(map_arguments(shift_index k))(analyse_args(analyse selected u)As ds).
Proof. apply analyse_args_map;intro d;apply analyse_shift. Qed.

Theorem analysis_shift_candidates selected k n(M:Term nat(k+n))d D A e :
  Analysis selected(S k+n)(shift_term k n M)d D A e <->
  exists G,Analysis selected(k+n)M d G A e /\ D=shift_context k G.
Proof.
  rewrite analysis_exact,analyse_shift;split.
  - destruct(analyse selected M d)as[[[G B]f]|]eqn:H;[|discriminate].
    cbn[option_map map_result];intro E;inversion E;subst.
    exists G;split;[now apply analysis_exact|reflexivity].
  - intros[G[H ->]];apply analysis_exact in H;rewrite H;reflexivity.
Qed.
Theorem analysis_shift selected k n(M:Term nat(k+n))d G A e :
  Analysis selected(S k+n)(shift_term k n M)d(shift_context k G)A e <->
  Analysis selected(k+n)M d G A e.
Proof.
  rewrite analysis_shift_candidates;split.
  - intros[D[H E]];apply shift_context_injective in E;now subst D.
  - intro H;exists G;auto.
Qed.
Theorem argument_analysis_shift_candidates selected k n(u:Term nat(k+n))As ds D e :
  ArgumentAnalysis selected(S k+n)(shift_term k n u)As ds D e <->
  exists G,ArgumentAnalysis selected(k+n)u As ds G e /\ D=shift_context k G.
Proof.
  rewrite arguments_exact,arguments_shift;split.
  - destruct(analyse_args(analyse selected u)As ds)as[[G f]|]eqn:H;[|discriminate].
    cbn[option_map map_arguments];intro E;inversion E;subst.
    exists G;split;[now apply arguments_exact|reflexivity].
  - intros[G[H ->]];apply arguments_exact in H;rewrite H;reflexivity.
Qed.
Theorem argument_analysis_shift selected k n(u:Term nat(k+n))As ds G e :
  ArgumentAnalysis selected(S k+n)(shift_term k n u)As ds(shift_context k G)e <->
  ArgumentAnalysis selected(k+n)u As ds G e.
Proof.
  rewrite argument_analysis_shift_candidates;split.
  - intros[D[H E]];apply shift_context_injective in E;now subst D.
  - intro H;exists G;auto.
Qed.
Theorem analysis_shift_zero selected n(M:Term nat n)d G A e :
  Analysis selected(S n)(shift M)d(shifted G)A e <-> Analysis selected n M d G A e.
Proof. exact(analysis_shift selected 0 n M d G A e). Qed.
Theorem analyse_shift_failure selected k n(M:Term nat(k+n))d :
  analyse selected(shift_term k n M)d=None <-> analyse selected M d=None.
Proof. rewrite analyse_shift;destruct(analyse selected M d)as[[[G A]e]|];cbn;split;congruence. Qed.
Theorem arguments_shift_failure selected k n(u:Term nat(k+n))As ds :
  analyse_args(analyse selected(shift_term k n u))As ds=None <->
  analyse_args(analyse selected u)As ds=None.
Proof. rewrite arguments_shift;destruct(analyse_args(analyse selected u)As ds)as[[G e]|];cbn;split;congruence. Qed.

(** The original independent checker keeps its acceptance/rejection too. *)
Definition map_judgment rho(GA:judgment) := let '(G,A):=GA in(map_context rho G,A).
Theorem infer_shift selected k n(M:Term nat(k+n))d :
  infer selected(shift_term k n M)d=option_map(map_judgment(shift_index k))(infer selected M d).
Proof.
  rewrite !analyse_exact,analyse_shift.
  destruct(analyse selected M d)as[[[G A]e]|];cbn[option_map map_result map_judgment execute];
    [destruct(CheckerComparisons.CheckerComparisons.eval e)|];reflexivity.
Qed.

Theorem raw_cutoff_shift_encode k n(M:Term nat(k+n)) :
  raw_rename(shift_index k)(encode_term M)=Some(encode_term(shift_term k n M)).
Proof. apply raw_rename_encode;intro i;symmetry;apply wr_numbers. Qed.

(** Arbitrary raw candidates are covered after the independent source scope
    check. Raw-renaming output is reconstructed, not assumed to be encoded. *)
Theorem raw_shift_source k n source target :
  Scoped(k+n)source -> raw_rename(shift_index k)source=Some target ->
  exists M:Term nat(k+n),source=encode_term M /\ target=encode_term(shift_term k n M).
Proof.
  intros Hs Hr;destruct(scoped_decode _ _ Hs)as[M Hm].
  pose proof(term_decode_encode _ _ _ Hm)as E;subst source.
  rewrite(raw_rename_encode M (S k+n)(shift_index k)(@Context.wr k n)(fun i=>eq_sym(wr_numbers k n i)))in Hr.
  inversion Hr;exists M;split;reflexivity.
Qed.
Theorem analyse_raw_shift selected k n source target d :
  Scoped(k+n)source -> raw_rename(shift_index k)source=Some target ->
  analyse_raw selected(S k+n)target d=
  option_map(map_result(shift_index k))(analyse_raw selected(k+n)source d).
Proof.
  intros Hs Hr;destruct(raw_shift_source _ _ _ _ Hs Hr)as[M[-> ->]].
  unfold analyse_raw;rewrite !term_roundtrip;apply analyse_shift.
Qed.
Theorem raw_analysis_shift_candidates selected k n source target d D A e :
  Scoped(k+n)source -> raw_rename(shift_index k)source=Some target ->
  (RawAnalysis selected(S k+n)target d D A e <->
   exists G,RawAnalysis selected(k+n)source d G A e /\ D=shift_context k G).
Proof.
  intros Hs Hr;rewrite raw_analysis_exact,(analyse_raw_shift selected k n source target d Hs Hr);split.
  - destruct(analyse_raw selected(k+n)source d)as[[[G B]f]|]eqn:H;[|discriminate].
    cbn[option_map map_result];intro E;inversion E;subst.
    exists G;split;[now apply raw_analysis_exact|reflexivity].
  - intros[G[H ->]];apply raw_analysis_exact in H;rewrite H;reflexivity.
Qed.
Theorem analyse_raw_shift_failure selected k n source target d :
  Scoped(k+n)source -> raw_rename(shift_index k)source=Some target ->
  (analyse_raw selected(S k+n)target d=None <-> analyse_raw selected(k+n)source d=None).
Proof.
  intros Hs Hr;rewrite(analyse_raw_shift _ _ _ _ _ _ Hs Hr).
  destruct(analyse_raw selected(k+n)source d)as[[[G A]e]|];cbn;split;congruence.
Qed.

End ResourceAnalysisShift.
Print Assumptions ResourceAnalysisShift.analyse_rename.
Print Assumptions ResourceAnalysisShift.analysis_shift.
Print Assumptions ResourceAnalysisShift.argument_analysis_shift.
Print Assumptions ResourceAnalysisShift.analyse_shift_failure.
Print Assumptions ResourceAnalysisShift.infer_shift.
Print Assumptions ResourceAnalysisShift.raw_analysis_shift_candidates.
Print Assumptions ResourceAnalysisShift.analyse_raw_shift_failure.

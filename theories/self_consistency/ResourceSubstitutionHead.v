(** The first occurrence-substitution slice: the bound variable is the
    function of one application. The input classifier obligation is retained,
    and contexts are reordered literally; no exchange rule is postulated. *)
From Stdlib Require Import Lists.List Bool.Bool Sorting.Permutation.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Reduction.
From PTSrk.SelfConsistency Require Import ResourceTypingAnalysis
 ResourceAnalysisShift ResourceOccurrenceSource ResourceSubstitutionRegularity.
Import ListNotations.
Module ResourceSubstitutionHead.
Import ResourceTyping.ResourceTyping ResourceTypingExpression.ResourceTypingExpression
 ResourceTypingAnalysis.ResourceTypingAnalysis CheckerComparisons.CheckerComparisons.
Definition one d := rcons d rnil.
Definition function_type A B := arrow(one A)B.
Definition body {n}(k:Term nat n) := app(var fzero)(shift k).
Definition source {n}(ann k u:Term nat n) := app(lam ann(body k))u.
Definition target {n}(k u:Term nat n) := app u k.
Definition input_proof A B dk du :=
 rapp(rabs(rapp(rvar(function_type A B))(one dk)))(one du).
Definition output_proof dk du := rapp du(one dk).
Definition argument_expression e T A := Both(Both e(Compare T A))(Truth true).
Definition source_expression A B C U ek eu :=
 Both(Both(type_expression(function_type A B))(argument_expression ek C A))
     (argument_expression eu U(function_type A B)).
Definition target_expression A C ek eu := Both eu(argument_expression ek C A).

Theorem original_beta n(ann k u:Term nat n) : source ann k u →ᵝ target k u.
Proof.
 pose proof(@step_beta nat n ann(body k)u)as H.
 change(source ann k u →ᵝ app u(subst(shift k)u))in H.
 rewrite ResourceOccurrenceSource.ResourceOccurrenceSource.subst_shift_exact in H.
 exact H.
Qed.
Lemma one_analysis selected n(k:Term nat n)dk G C e A :
 Analysis selected n k dk G C e ->
 ArgumentAnalysis selected n k(one A)(one dk)G(argument_expression e C A).
Proof. intro H;rewrite <-(app_nil_r G)at 1;constructor;[exact H|constructor]. Qed.

Theorem source_analysis selected n(ann k u:Term nat n) A B dk du Gk Gu C U ek eu :
 Analysis selected n k dk Gk C ek -> Analysis selected n u du Gu U eu ->
 Analysis selected n(source ann k u)(input_proof A B dk du)(Gk++Gu)B
   (source_expression A B C U ek eu).
Proof.
 intros Hk Hu;unfold source,input_proof,source_expression.
 eapply analysis_application with(As:=one(function_type A B)).
 - replace Gk with (outer((0,function_type A B)::shifted Gk)).
   2:{ cbn[outer];apply ResourceAnalysisShift.ResourceAnalysisShift.shift_context_zero_outer. }
   replace (one(function_type A B)) with
     (bound((0,function_type A B)::shifted Gk)).
   2:{ cbn[bound];rewrite ResourceAnalysisShift.ResourceAnalysisShift.shift_context_zero_bound;reflexivity. }
   apply analysis_lambda;unfold body.
   eapply analysis_application with(G:=[(0,function_type A B)])(D:=shifted Gk)(As:=one A);[constructor|].
   apply one_analysis,ResourceAnalysisShift.ResourceAnalysisShift.analysis_shift_zero;exact Hk.
 - apply one_analysis;exact Hu.
Qed.
Theorem target_analysis selected n(k u:Term nat n) A B dk du Gk Gu C ek eu :
 Analysis selected n k dk Gk C ek ->
 Analysis selected n u du Gu(function_type A B)eu ->
 Analysis selected n(target k u)(output_proof dk du)(Gu++Gk)B
   (target_expression A C ek eu).
Proof. intros Hk Hu;unfold target,output_proof,target_expression;eapply analysis_application;[exact Hu|now apply one_analysis]. Qed.

Theorem compatible_evaluation selected n(u:Term nat n)du Gu A B C ek eu :
 Analysis selected n u du Gu(function_type A B)eu ->
 eval(source_expression A B C(function_type A B)ek eu)=eval(target_expression A C ek eu).
Proof.
 intro Hu;unfold source_expression,target_expression,argument_expression;cbn[eval].
 rewrite code_eqb_reflexive,(proj1(types_expression_exact(function_type A B))).
 destruct(eval eu)eqn:He.
 - rewrite(ResourceSubstitutionRegularity.ResourceSubstitutionRegularity.analysis_type_guard
   selected n u du Gu(function_type A B)eu Hu He);cbn.
   now rewrite !andb_true_r.
 - now rewrite !andb_false_r.
Qed.

(** Exact output-neutral computation, including incompatible or rejected
    children. It records the discarded classifier comparison literally. *)
Lemma source_compute selected n(ann k u:Term nat n) A B dk du :
 analyse selected(source ann k u)(input_proof A B dk du)=
 match analyse selected k dk,analyse selected u du with
 |Some(Gk,C,ek),Some(Gu,U,eu)=>
   Some(Gk++Gu,B,source_expression A B C U ek eu)
 |_,_=>None end.
Proof.
 unfold source,body,input_proof.
 cbn[analyse rapp rabs rvar function_type arrow one rcons rnil analyse_args].
 fold (@analyse selected(S n));fold(@analyse selected n).
 pose proof(ResourceAnalysisShift.ResourceAnalysisShift.analyse_shift selected 0 n k dk)as Hshift.
 rewrite ResourceAnalysisShift.ResourceAnalysisShift.shift_term_zero in Hshift.
 cbn[Nat.add]in Hshift;rewrite Hshift.
 destruct(analyse selected k dk)as[[[Gk C]ek]|];cbn;[|reflexivity].
 rewrite !app_nil_r.
 pose proof(ResourceAnalysisShift.ResourceAnalysisShift.shift_context_zero_bound Gk)as Hb.
 pose proof(ResourceAnalysisShift.ResourceAnalysisShift.shift_context_zero_outer Gk)as Ho.
 unfold ResourceAnalysisShift.ResourceAnalysisShift.shift_context in Hb,Ho.
 cbn[ResourceAnalysisShift.ResourceAnalysisShift.shift_index]in Hb,Ho.
 rewrite Hb,Ho.
 destruct(analyse selected u du)as[[[Gu U]eu]|];cbn;rewrite ?app_nil_r;reflexivity.
Qed.

Theorem source_components selected n(ann k u:Term nat n) A B dk du H T e :
 Analysis selected n(source ann k u)(input_proof A B dk du)H T e ->
 exists Gk Gu C U ek eu,
 Analysis selected n k dk Gk C ek /\ Analysis selected n u du Gu U eu /\
 H=Gk++Gu /\ T=B /\ e=source_expression A B C U ek eu.
Proof.
 rewrite analysis_exact,source_compute.
 destruct(analyse selected k dk)as[[[Gk C]ek]|]eqn:Hk;[|discriminate].
 destruct(analyse selected u du)as[[[Gu U]eu]|]eqn:Hu;[|discriminate].
 intro Hout;inversion Hout;subst;exists Gk,Gu,C,U,ek,eu.
 repeat split;try reflexivity;now apply analysis_exact.
Qed.
Lemma accepted_analysis selected n(M:Term nat n)d H T :
 infer selected M d=Some(H,T) ->
 exists e,Analysis selected n M d H T e /\ eval e=true.
Proof.
 rewrite analyse_exact;unfold execute.
 destruct(analyse selected M d)as[[[G A]e]|]eqn:Ha;[|discriminate].
 destruct(eval e)eqn:He;[|discriminate].
 intro Hout;inversion Hout;subst;exists e;split;[now apply analysis_exact|exact He].
Qed.
Lemma analysis_accept selected n(M:Term nat n)d G T e :
 Analysis selected n M d G T e ->eval e=true ->infer selected M d=Some(G,T).
Proof. intros Ha He;rewrite analyse_exact,(proj1(analysis_exact _ _ _ _ _ _ _)Ha);unfold execute;now rewrite He. Qed.

(** Compatibility is reconstructed from accepted source comparisons; neither
    target acceptance nor child classifier formation is assumed. *)
Theorem accepted_source_forward selected n(ann k u:Term nat n) A B dk du H T :
 infer selected(source ann k u)(input_proof A B dk du)=Some(H,T) ->
 exists Gk Gu ek eu,
 Analysis selected n k dk Gk A ek /\
 Analysis selected n u du Gu(function_type A B)eu /\
 eval ek=true /\ eval eu=true /\ H=Gk++Gu /\ T=B /\
 infer selected(target k u)(output_proof dk du)=Some(Gu++Gk,B) /\
 Permutation H(Gu++Gk).
Proof.
 intro Hsrc;destruct(accepted_analysis _ _ _ _ _ _ Hsrc)as[e[Ha He]].
 destruct(source_components _ _ _ _ _ _ _ _ _ _ _ _ Ha)
   as[Gk[Gu[C[U[ek[eu[Hk[Hu[->[-> ->]]]]]]]]]].
 unfold source_expression,argument_expression in He;cbn[eval]in He.
 repeat rewrite andb_true_iff in He.
 destruct He as[[HF[[Hek HCA]Ht]][[Heu HUF]Ht']].
 apply code_eqb_correct in HCA;apply code_eqb_correct in HUF;subst C U.
 exists Gk,Gu,ek,eu;repeat split;try assumption;try reflexivity.
 - eapply analysis_accept;[eapply target_analysis;eassumption|].
   unfold target_expression,argument_expression;cbn[eval];rewrite Hek,Heu,code_eqb_reflexive;reflexivity.
 - apply Permutation_app_comm.
Qed.


(** Total proof-spine recognition. Successful rewriting RETAINS the domain
    and result of the discarded head declaration, for compatibility checks.
    It never tests checker acceptance. *)
Definition unary tag (d:StructuralCodes.code) :=
 match d with StructuralCodes.Pair(StructuralCodes.Atom t)x =>
   if tag_eqb t tag then Some x else None | _=>None end.
Definition binary tag d :=
 match unary tag d with Some(StructuralCodes.Pair x y)=>Some(x,y)|_=>None end.
Definition singleton d :=
 match binary StructuralCodes.GExtend d with
 |Some(x,z)=>if CheckerComparisons.CheckerComparisons.code_eqb z rnil then Some x else None
 |None=>None end.
Definition function_fields d :=
 match binary StructuralCodes.TPi d with
 |Some(As,B)=>match singleton As with Some A=>Some(A,B)|None=>None end
 |None=>None end.
Definition parse_head d :=
 match binary StructuralCodes.CApplication d with
 |Some(df,ds)=>match unary StructuralCodes.CAbstraction df with
 |Some(db)=>match binary StructuralCodes.CApplication db with
 |Some(dx,dks)=>match unary StructuralCodes.CVar dx with
 |Some(F)=>match function_fields F with
 |Some(A,B)=>match singleton dks,singleton ds with
 |Some(dk),Some(du)=>Some(A,B,dk,du)|_,_=>None end
 |None=>None end |None=>None end |None=>None end |None=>None end |None=>None end.
Definition contract_head d :=
 match parse_head d with Some(A,B,dk,du)=>Some(function_type A B,output_proof dk du)|None=>None end.
Lemma unary_exact t d x : unary t d=Some x <->d=StructuralCodes.Pair(StructuralCodes.Atom t)x.
Proof.
 destruct d as[s|h y];[split;discriminate|].
 destruct h as[s|p q];[|split;discriminate].
 cbn[unary];destruct(tag_eqb s t)eqn:Hst.
 - apply tag_eqb_correct in Hst;subst;split;intro H;inversion H;reflexivity.
 - split;[discriminate|intro H;inversion H;subst;rewrite(proj2(tag_eqb_correct t t)eq_refl)in Hst;discriminate].
Qed.
Lemma binary_exact t d x y : binary t d=Some(x,y) <->
 d=StructuralCodes.Pair(StructuralCodes.Atom t)(StructuralCodes.Pair x y).
Proof.
 unfold binary;destruct(unary t d)as[[s|p q]|]eqn:H;try(split;[discriminate|intro Hd;subst d;cbn[unary]in H;rewrite(proj2(tag_eqb_correct t t)eq_refl)in H;discriminate]).
 split.
 - intro E;inversion E;subst;now apply unary_exact in H.
 - intro Hd;subst d;apply unary_exact in H;inversion H;reflexivity.
Qed.
Lemma singleton_exact d x : singleton d=Some x <->d=one x.
Proof.
 unfold singleton;destruct(binary StructuralCodes.GExtend d)as[[p q]|]eqn:H.
 - destruct(CheckerComparisons.CheckerComparisons.code_eqb q rnil)eqn:Hq.
   + apply code_eqb_correct in Hq;subst q;split.
     * intro E;inversion E;subst;now apply binary_exact in H.
     * intro Hd;subst;apply binary_exact in H;inversion H;reflexivity.
   + split;[discriminate|intro Hd;subst;apply binary_exact in H;inversion H;subst;rewrite code_eqb_reflexive in Hq;discriminate].
 - split;[discriminate|intro Hd;subst;assert(binary StructuralCodes.GExtend(one x)=Some(x,rnil))by(apply binary_exact;reflexivity);congruence].
Qed.
Lemma function_fields_exact d A B : function_fields d=Some(A,B) <->d=function_type A B.
Proof.
 unfold function_fields;destruct(binary StructuralCodes.TPi d)as[[As C]|]eqn:H.
 - destruct(singleton As)as[X|]eqn:Hs.
   + split.
     * intro E;inversion E;subst;apply singleton_exact in Hs;subst;now apply binary_exact in H.
     * intro Hd;subst;apply binary_exact in H;inversion H;subst;apply singleton_exact in Hs;inversion Hs;reflexivity.
   + split;[discriminate|intro Hd;subst;apply binary_exact in H;inversion H;subst;assert(singleton(one A)=Some A)by(apply singleton_exact;reflexivity);congruence].
 - split;[discriminate|intro Hd;subst;assert(binary StructuralCodes.TPi(function_type A B)=Some(one A,B))by(apply binary_exact;reflexivity);congruence].
Qed.
Theorem parse_head_exact d A B dk du :
 parse_head d=Some(A,B,dk,du) <-> d=input_proof A B dk du.
Proof.
 split.
 - unfold parse_head.
   destruct(binary StructuralCodes.CApplication d)as[[df ds]|]eqn:H1;[|discriminate].
   destruct(unary StructuralCodes.CAbstraction df)as[db|]eqn:H2;[|discriminate].
   destruct(binary StructuralCodes.CApplication db)as[[dx dks]|]eqn:H3;[|discriminate].
   destruct(unary StructuralCodes.CVar dx)as[F|]eqn:H4;[|discriminate].
   destruct(function_fields F)as[[X Y]|]eqn:H5;[|discriminate].
   destruct(singleton dks)as[k|]eqn:H6;[|discriminate].
   destruct(singleton ds)as[u|]eqn:H7;[|discriminate].
   intro E;inversion E;subst X Y k u.
   apply binary_exact in H1;apply unary_exact in H2;apply binary_exact in H3;
   apply unary_exact in H4;apply function_fields_exact in H5;
   apply singleton_exact in H6;apply singleton_exact in H7.
   subst;reflexivity.
 - intros->;reflexivity.
Qed.
Theorem contract_head_exact A B dk du :
 contract_head(input_proof A B dk du)=Some(function_type A B,output_proof dk du).
Proof. reflexivity. Qed.
Theorem parser_accepted_source selected n(ann k u:Term nat n)d A B dk du H T :
 parse_head d=Some(A,B,dk,du) ->infer selected(source ann k u)d=Some(H,T) ->
 exists Gk Gu ek eu,
 Analysis selected n k dk Gk A ek /\
 Analysis selected n u du Gu(function_type A B)eu /\
 eval ek=true /\ eval eu=true /\ H=Gk++Gu /\ T=B /\
 contract_head d=Some(function_type A B,output_proof dk du) /\
 infer selected(target k u)(output_proof dk du)=Some(Gu++Gk,B) /\
 Permutation H(Gu++Gk).
Proof.
 intros Hp Hs;apply parse_head_exact in Hp;subst d.
 destruct(accepted_source_forward _ _ _ _ _ _ _ _ _ _ _ Hs)
 as[Gk[Gu[ek[eu[Hk[Hu[Hek[Heu[HH[HT[Ho HP]]]]]]]]]]].
 exists Gk,Gu,ek,eu;repeat split;try assumption;apply contract_head_exact.
Qed.


(** With independently reconstructed matching argument classifier, BOTH
    outcomes are preserved. This is not equality of residual expressions or
    of their ordered context labels. *)
Theorem compatible_checker_outcomes selected n(ann k u:Term nat n) A B dk du Gk Gu C ek eu :
 Analysis selected n k dk Gk C ek ->
 Analysis selected n u du Gu(function_type A B)eu ->
 (infer selected(source ann k u)(input_proof A B dk du)=Some(Gk++Gu,B) <->
  infer selected(target k u)(output_proof dk du)=Some(Gu++Gk,B)) /\
 (infer selected(source ann k u)(input_proof A B dk du)=None <->
  infer selected(target k u)(output_proof dk du)=None).
Proof.
 intros Hk Hu.
 pose proof(proj1(analysis_exact _ _ _ _ _ _ _)(source_analysis selected n ann k u A B dk du Gk Gu C(function_type A B)ek eu Hk Hu))as Hs.
 pose proof(proj1(analysis_exact _ _ _ _ _ _ _)(target_analysis selected n k u A B dk du Gk Gu C ek eu Hk Hu))as Ht.
 rewrite !analyse_exact,Hs,Ht;unfold execute.
 rewrite(compatible_evaluation _ _ _ _ _ _ _ _ _ _ Hu).
 destruct(eval(target_expression A C ek eu));split;split;intro H;try reflexivity;discriminate.
Qed.
Theorem incompatible_source_rejected selected n(ann k u:Term nat n) A B dk du Gk Gu C U ek eu :
 Analysis selected n k dk Gk C ek ->Analysis selected n u du Gu U eu ->
 U<>function_type A B ->infer selected(source ann k u)(input_proof A B dk du)=None.
Proof.
 intros Hk Hu Hbad;rewrite analyse_exact.
 rewrite(proj1(analysis_exact _ _ _ _ _ _ _)(source_analysis selected n ann k u A B dk du Gk Gu C U ek eu Hk Hu)).
 unfold execute,source_expression,argument_expression;cbn[eval].
 rewrite(proj2(code_eqb_false U(function_type A B))Hbad),!andb_false_r;reflexivity.
Qed.
Theorem parse_head_failure d : parse_head d=None <->
 forall A B dk du,d<>input_proof A B dk du.
Proof.
 split.
 - intros H A B dk du Hd;subst;discriminate.
 - intro H;destruct(parse_head d)as[[[[A B]dk]du]|]eqn:Hp;[|reflexivity].
   exfalso;apply(H A B dk du),parse_head_exact;exact Hp.
Qed.

End ResourceSubstitutionHead.
Print Assumptions ResourceSubstitutionHead.original_beta.
Print Assumptions ResourceSubstitutionHead.source_analysis.
Print Assumptions ResourceSubstitutionHead.target_analysis.
Print Assumptions ResourceSubstitutionHead.compatible_evaluation.
Print Assumptions ResourceSubstitutionHead.source_components.
Print Assumptions ResourceSubstitutionHead.accepted_source_forward.
Print Assumptions ResourceSubstitutionHead.parse_head_exact.
Print Assumptions ResourceSubstitutionHead.parser_accepted_source.
Print Assumptions ResourceSubstitutionHead.compatible_checker_outcomes.
Print Assumptions ResourceSubstitutionHead.incompatible_source_rejected.
Print Assumptions ResourceSubstitutionHead.parse_head_failure.

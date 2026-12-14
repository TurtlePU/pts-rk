(** Freeze a whole Robinson sequent before choosing numerals or proof terms
    for its hypotheses. Specializing the original annotated term is direct
    application. Its size is additive in the supplied proof terms. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Typing Context Ranks Inversions Preservation.
From PTSrk.NormalizationComplexity Require Import Bounds Morphisms RedexRanks AutomaticBound.
From Interpretation_of_R Require Import DirectRKernel DirectRStructural.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFirstOrder DirectRFunctionalSyntax
 DirectRFunctionalTranslation DirectRTheorem7.
From Pi1Limits Require Import GroundDegree GroundDegreeSearch GroundDegreeNormal GroundDegreeMarks
 GroundDegreeContext GroundProofArguments.
Import DirectRKernel.Core Structural Codes FirstOrder ListNotations.
Unset Implicit Arguments.

Definition curried {n} (G:list(formula n))(p:formula n) := fold_right implication p G.
Lemma close_context {n} G (p:formula n) (d:FunctionalSyntax.derives G p):FunctionalSyntax.derives [] (curried G p).
Proof.
 assert(close:forall ps ctx,FunctionalSyntax.derives (rev ps++ctx)p -> FunctionalSyntax.derives ctx(curried ps p)).
 { induction ps as [|A ps ih];intros ctx src;[exact src|]. apply FunctionalSyntax.implication_intro,ih.
   cbn[rev]in src;rewrite <-app_assoc in src;exact src. }
 apply close. eapply FunctionalSyntax.weakening;[exact d|]. intros B inside;apply in_or_app;left;exact(proj1(in_rev G B) inside).
Qed.
Lemma close_digits n (p:formula n): FunctionalSyntax.derives [] p -> FunctionalSyntax.derives [] (quantify n p).
Proof. revert p;induction n;intros p d;[exact d|apply IHn,FunctionalSyntax.universal_intro;exact d]. Qed.
Definition operator n G (p:formula n)(d:FunctionalSyntax.derives G p) :=
 proj1_sig(Theorem7.effective_deduction _ (close_digits n _ (close_context G p d))).
Lemma operator_typed n G (p:formula n)(d:FunctionalSyntax.derives G p):
 Typed ε (operator n G p d) (translate_formula (quantify n (curried G p)) vacant).
Proof. pose proof(proj2_sig(Theorem7.effective_deduction _ (close_digits n _ (close_context G p d))))as ok.
 unfold sentence_translation in ok. replace(translate_formula _ vacant)with(@sentence_translation (quantify n(curried G p)));[exact ok|].
 apply FunctionalTranslation.formula_ext;intro i;inversion i.
Qed.
Definition limit n G (p:formula n)(d:FunctionalSyntax.derives G p):=Nat.max 14(conservativeRank(operator n G p d)).
Definition cost {n}(args:list(Term nat n)):=fold_right(fun t rest=>S(nodes t+rest))0 args.
Lemma cost_exact {n}(args:list(Term nat n)):forall t,nodes(fold_left (@app nat n) args t)=nodes t+cost args.
Proof. induction args;intros;cbn [fold_left cost fold_right];[lia|rewrite IHargs;cbn [nodes];unfold cost;lia]. Qed.
Definition callee {n} G (t:Term nat n) d:=ranks G t d /\ live G t d.
Lemma consume {n k} (D:Ctx nat n) (p:formula k) env d ps args
 (ports:Forall2(fun P a=>Typed D a (translate_formula P env) /\ live D a d)ps args) :
 @wf nat RankSorts n D -> forall f,Typed D f(translate_formula(curried ps p)env) -> callee D f d ->
 Typed D (fold_left (@app nat n) args f)(translate_formula p env) /\ callee D (fold_left (@app nat n) args f) d.
Proof.
 intros wfD;induction ports as [|A a ps args [arg active] rem ih];intros f fn [rank fn_live];[exact(conj fn(conj rank fn_live))|].
 apply ih;[eapply arrow_application;[exact fn|exact arg]|]. split.
 - intros q hq;destruct(typing_type_rank _ _ _ wfD fn)as [s sr].
   eapply Nat.le_trans;[exact(application_rank_le_function D f a q s wfD hq sr)|apply rank,sr].
 - exact(conj rank(conj fn_live active)).
Qed.

Definition specialize k G (p:formula k)(d:FunctionalSyntax.derives G p) v args :=
 fold_left (@app nat 0) args (run(operator k G p d) k v).
Theorem compiled k G (p:formula k)(d:FunctionalSyntax.derives G p) :
 forall v args bound degree,(forall i,v i<=bound) -> limit k G p d<=degree ->
 Forall2(fun P a=>Typed ε a(translate_formula P (digits v)) /\ live ε a degree)G args ->
 let t:=specialize k G p d v args in Typed ε t(translate_formula p (digits v)) /\
 nodes t<=nodes(operator k G p d)+k*(3*coefficient*(S bound)^2+2)+cost args /\
 exists m,labels ε t m /\ lambda_max m<=degree.
Proof.
 intros v args bound degree small room ports t;unfold limit in room.
 pose proof(operator_typed k G p d)as typed;set(f:=operator k G p d)in *.
 assert(root:bounded ε f degree).
 { destruct(fixed_bound _ _ typed)as [r body]. split;[intros q hq;specialize(r q hq);lia|eapply relax;[|exact body];lia]. }
 destruct(run_bound k(curried G p) _ ε f v degree wf_empty ltac:(lia) typed root)as [r body].
 destruct(consume ε p (digits v) degree G args ports wf_empty (run f k v)
   (run_typed k(curried G p) _ ε f v typed) (conj r (inside_live _ _ _ body)))as [result [_ active]].
 change (Typed ε t (translate_formula p (digits v))) in result. split;[exact result|]. split.
 - unfold t,specialize;fold f;rewrite cost_exact. pose proof(run_size f k v bound small);lia.
 - destruct(mark_original _ _ _ wf_empty result)as [m tag]. exists m;split;[exact tag|eapply label_bound;eassumption].
Qed.
Print Assumptions compiled.

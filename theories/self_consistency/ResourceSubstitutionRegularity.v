(** Classifier formation follows from the independent resource rules.
    No original PTS typing or desired target acceptance is used. *)
From Stdlib Require Import Lists.List Bool.Bool.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.SelfConsistency Require Import ResourceTypingAnalysis.
Import ListNotations.
Module ResourceSubstitutionRegularity.
Import ResourceTyping.ResourceTyping ResourceTypingAnalysis.ResourceTypingAnalysis.
Definition ContextForm (G:context) := Forall(fun p=>TypeForm(snd p))G.
Lemma context_append G D : ContextForm G -> ContextForm D -> ContextForm(G++D).
Proof. intros HG HD;apply Forall_app;split;assumption. Qed.
Lemma context_outer G : ContextForm G -> ContextForm(outer G).
Proof.
 intro H;induction H as[|[i A]G HA HG IH];[constructor|].
 destruct i;cbn[outer];[exact IH|constructor;assumption].
Qed.
Lemma context_bound G : ContextForm G -> TypesForm(bound G).
Proof.
 intro H;induction H as[|[i A]G HA HG IH];[constructor|].
 destruct i;cbn[bound];[constructor;assumption|exact IH].
Qed.
Theorem resource_forms selected :
 (forall n G M A,Derives selected n G M A -> ContextForm G /\ TypeForm A) /\
 (forall n G u As,Arguments selected n G u As -> ContextForm G /\ TypesForm As).
Proof.
 apply resource_ind.
 - intro n;split;constructor.
 - intros n i A HA;split;[constructor;[exact HA|constructor]|exact HA].
 - intros n G ann body B H [HG HB];split.
   + apply context_outer;exact HG.
   + constructor;[apply context_bound;exact HG|exact HB].
 - intros n G D f u As B Hf [HG HF] Hu [HD HAs];split.
   + apply context_append;assumption.
   + inversion HF;assumption.
 - intros n u;split;constructor.
 - intros n G D u A As H [HG HA] K [HD HAs];split.
   + apply context_append;assumption.
   + constructor;assumption.
Qed.
Theorem analysis_forms selected n M d G A e :
 Analysis selected n M d G A e -> CheckerComparisons.CheckerComparisons.eval e=true ->
 ContextForm G /\ TypeForm A.
Proof.
 intros H He;apply(proj1(resource_forms selected) n G M A).
 eapply infer_sound with(d:=d).
 rewrite ResourceTypingExpression.ResourceTypingExpression.analyse_exact.
 rewrite(proj1(analysis_exact _ _ _ _ _ _ _)H).
 unfold ResourceTypingExpression.ResourceTypingExpression.execute;now rewrite He.
Qed.
Theorem analysis_type_guard selected n M d G A e :
 Analysis selected n M d G A e -> CheckerComparisons.CheckerComparisons.eval e=true -> typeb A=true.
Proof. intros H He;apply typeb_exact;exact(proj2(analysis_forms _ _ _ _ _ _ _ H He)). Qed.
End ResourceSubstitutionRegularity.
Print Assumptions ResourceSubstitutionRegularity.resource_forms.
Print Assumptions ResourceSubstitutionRegularity.analysis_forms.
Print Assumptions ResourceSubstitutionRegularity.analysis_type_guard.

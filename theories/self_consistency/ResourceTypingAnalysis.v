(** Independent constructor trace for the output-neutral resource analysis.
    Rules produce candidate context/type/expression; they do not assume or
    compute acceptance.  The exact graph is external Rocq data/propositions;
    no internally represented parser or graph-induction term is claimed. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.SelfConsistency Require Import StructuralCodes ResourceTyping ResourceTypingExpression.
Import ListNotations.

Module ResourceTypingAnalysis.
Import ResourceTyping.ResourceTyping.
Module X := ResourceTypingExpression.ResourceTypingExpression.
Module E := CheckerComparisons.CheckerComparisons.

Inductive Analysis(selected:nat) : forall n,Term nat n->code->context->code->E.Expr->Prop :=
| analysis_constant n r : Analysis selected n (𝓤 r) rconst [] ground
    (E.Compare(encode_nat r)(encode_nat selected))
| analysis_variable n (i:Fin n) A : Analysis selected n(var i)(rvar A)
    [(fin_number i,A)] A (X.type_expression A)
| analysis_lambda n G (annotation:Term nat n) body d B e :
    Analysis selected(S n)body d G B e ->
    Analysis selected n(lam annotation body)(rabs d)(outer G)(arrow(bound G)B)e
| analysis_application n G D (f u:Term nat n) df ds As B e es :
    Analysis selected n f df G (arrow As B)e ->
    ArgumentAnalysis selected n u As ds D es ->
    Analysis selected n(app f u)(rapp df ds)(G++D)B(E.Both e es)
with ArgumentAnalysis(selected:nat) : forall n,Term nat n->code->code->context->E.Expr->Prop :=
| analysis_nil n(u:Term nat n) : ArgumentAnalysis selected n u rnil rnil [] (E.Truth true)
| analysis_cons n G D(u:Term nat n)A As d ds T e es :
    Analysis selected n u d G T e ->
    ArgumentAnalysis selected n u As ds D es ->
    ArgumentAnalysis selected n u(rcons A As)(rcons d ds)(G++D)
      (E.Both(E.Both e(E.Compare T A))es).

Scheme analysis_ind := Induction for Analysis Sort Prop
with argument_analysis_ind := Induction for ArgumentAnalysis Sort Prop.
Combined Scheme analysis_mutind from analysis_ind,argument_analysis_ind.
Theorem analysis_compute selected :
  (forall n M d G A e,Analysis selected n M d G A e -> X.analyse selected M d=Some(G,A,e)) /\
  (forall n u As ds G e,ArgumentAnalysis selected n u As ds G e ->
    X.analyse_args(X.analyse selected u)As ds=Some(G,e)).
Proof.
  apply analysis_mutind;intros;try reflexivity.
  - cbn[X.analyse rabs];now rewrite H.
  - cbn[X.analyse rapp];rewrite H;cbn[arrow];now rewrite H0.
  - cbn[X.analyse_args rcons];now rewrite H,H0.
Qed.

Lemma arguments_reconstruct selected n(u:Term nat n) :
  (forall d G A e,X.analyse selected u d=Some(G,A,e)->Analysis selected n u d G A e) ->
  forall As ds G e,X.analyse_args(X.analyse selected u)As ds=Some(G,e)->
    ArgumentAnalysis selected n u As ds G e.
Proof.
  intro Hu;fix IH 1;intros As ds G e H.
  destruct As as[t|h fields].
  - destruct t;try discriminate.
    destruct ds as[t|h a];[destruct t;try discriminate|discriminate].
    inversion H;constructor.
  - destruct h as[t|h a];[destruct t;try discriminate|discriminate].
    destruct fields as[t|A As];[discriminate|].
    destruct ds as[t|h fields];[discriminate|].
    destruct h as[t|h a];[destruct t;try discriminate|discriminate].
    destruct fields as[t|d rest];[discriminate|].
    cbn[X.analyse_args] in H.
    destruct(X.analyse selected u d)as[[[D T]q]|]eqn:Hd;[|discriminate].
    destruct(X.analyse_args(X.analyse selected u)As rest)as[[F es]|]eqn:Hr;[|discriminate].
    inversion H;subst;constructor;[eapply Hu;exact Hd|eapply IH;exact Hr].
Qed.
Theorem analysis_reconstruct selected n(M:Term nat n) : forall d G A e,
  X.analyse selected M d=Some(G,A,e)->Analysis selected n M d G A e.
Proof.
  induction M as[n r|n D IHD B IHB|n i|n ann IHann b IHb|n f IHf u IHu];intros d G A e H.
  - destruct d as[t|h a];[destruct t;try discriminate|discriminate].
    inversion H;constructor.
  - discriminate.
  - destruct d as[t|h A'];[discriminate|].
    destruct h as[t|h a];[destruct t;try discriminate|discriminate].
    inversion H;constructor.
  - destruct d as[t|h db];[discriminate|].
    destruct h as[t|h a];[destruct t;try discriminate|discriminate].
    cbn[X.analyse] in H;destruct(X.analyse selected b db)as[[[D T]q]|]eqn:Hb;[|discriminate].
    inversion H;subst;constructor;eapply IHb;exact Hb.
  - destruct d as[t|h fields];[discriminate|].
    destruct h as[t|h a];[destruct t;try discriminate|discriminate].
    destruct fields as[t|df ds];[discriminate|].
    cbn[X.analyse] in H;destruct(X.analyse selected f df)as[[[D T]q]|]eqn:Hf;[|discriminate].
    destruct T as[t|h fields];[discriminate|].
    destruct h as[t|h a];[destruct t;try discriminate|discriminate].
    destruct fields as[t|As B];[discriminate|].
    destruct(X.analyse_args(X.analyse selected u)As ds)as[[F es]|]eqn:Hs;[|discriminate].
    inversion H;subst;eapply analysis_application.
    + eapply IHf;exact Hf.
    + eapply arguments_reconstruct;[exact IHu|exact Hs].
Qed.
Theorem analysis_exact selected n(M:Term nat n)d G A e :
  Analysis selected n M d G A e <-> X.analyse selected M d=Some(G,A,e).
Proof. split;[apply(proj1(analysis_compute selected))|apply analysis_reconstruct]. Qed.
Theorem arguments_exact selected n(u:Term nat n)As ds G e :
  ArgumentAnalysis selected n u As ds G e <-> X.analyse_args(X.analyse selected u)As ds=Some(G,e).
Proof. split;[apply(proj2(analysis_compute selected))|apply arguments_reconstruct,analysis_reconstruct]. Qed.

(** Raw graph inputs reconstruct an ORIGINAL scoped annotated source. *)
Inductive RawAnalysis(selected n:nat)(source proof:code)G A e : Prop :=
| raw_analysis (M:Term nat n) : source=encode_term M ->
    Analysis selected n M proof G A e -> RawAnalysis selected n source proof G A e.
Definition analyse_raw selected n source proof : option X.result :=
  match decode_term source n with Some M=>X.analyse selected M proof|None=>None end.
Theorem raw_analysis_compute selected n source proof G A e :
  RawAnalysis selected n source proof G A e -> analyse_raw selected n source proof=Some(G,A,e).
Proof. intros[M Hs Ha];subst source;unfold analyse_raw;rewrite term_roundtrip;now apply analysis_exact. Qed.

Theorem raw_analysis_reconstruct selected n source proof G A e :
  analyse_raw selected n source proof=Some(G,A,e)->RawAnalysis selected n source proof G A e.
Proof.
  unfold analyse_raw;destruct(decode_term source n)as[M|]eqn:Hm;[|discriminate].
  intro H;eapply raw_analysis with (M:=M);[symmetry;exact(term_decode_encode _ _ _ Hm)|now apply analysis_exact].
Qed.
Theorem raw_analysis_exact selected n source proof G A e :
  RawAnalysis selected n source proof G A e <-> analyse_raw selected n source proof=Some(G,A,e).
Proof. split;[apply raw_analysis_compute|apply raw_analysis_reconstruct]. Qed.
Theorem raw_analysis_failure selected n source proof :
  analyse_raw selected n source proof=None <->
  forall G A e,~RawAnalysis selected n source proof G A e.
Proof.
  split.
  - intros H G A e Ha;apply raw_analysis_exact in Ha;congruence.
  - intro H;destruct(analyse_raw selected n source proof)as[[[G A]e]|]eqn:Hr;[|reflexivity].
    exfalso;eapply H,raw_analysis_exact;exact Hr.
Qed.
Theorem raw_analysis_provenance selected n source proof G A e :
  RawAnalysis selected n source proof G A e -> X.expression selected n source proof=e.
Proof.
  intros[M Hs Ha];subst source;rewrite X.expression_quote.
  apply analysis_exact in Ha;now rewrite Ha.
Qed.
Theorem raw_analysis_validity selected n source proof G A e :
  RawAnalysis selected n source proof G A e -> valid selected n source proof=E.eval e.
Proof. intro H;rewrite <-X.expression_exact;now rewrite(raw_analysis_provenance _ _ _ _ _ _ _ H). Qed.
Theorem raw_analysis_unique selected n source proof G A e D B f :
  RawAnalysis selected n source proof G A e -> RawAnalysis selected n source proof D B f ->
  G=D /\ A=B /\ e=f.
Proof. intros H1 H2;apply raw_analysis_exact in H1,H2;rewrite H1 in H2;inversion H2;auto. Qed.

(** A trace can be present with a false residual: graph membership is not
    an acceptance assertion in disguise. *)
Theorem malformed_type_still_analysed selected :
  Analysis selected 1(var fzero)(rvar rnil)[(0,rnil)]rnil(E.Truth false).
Proof. exact(analysis_variable selected 1 fzero rnil). Qed.
Theorem malformed_type_rejected selected :
  valid selected 1(encode_term(var(@fzero 0)))(rvar rnil)=false.
Proof. reflexivity. Qed.

Print Assumptions analysis_compute.
Print Assumptions analysis_reconstruct.
Print Assumptions arguments_exact.
Print Assumptions raw_analysis_exact.
Print Assumptions raw_analysis_provenance.
Print Assumptions raw_analysis_validity.
Print Assumptions malformed_type_rejected.
End ResourceTypingAnalysis.

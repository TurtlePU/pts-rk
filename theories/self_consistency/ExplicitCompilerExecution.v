(** A costed execution of the full explicit-source compiler. Data records
    omit erased checking proofs. Every term operation, context query and
    classifier scan calls an instrumented implementation. The None branches
    of classifier extraction are proved unreachable by the erasure theorem. *)
From Stdlib Require Import Arith.PeanoNat.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Runtime.
From PTSrk.SelfConsistency Require Import NativeProofCodes ExplicitJudgments
  CertificateTraversalCost CertificateCongruenceCost CertificateEqualityCost
  CertificateLookupCost CertificatePacketCost CertificateProductCost.

Module ExplicitCompilerExecution.
Import NativeProofCodes.NativeProofCodes ExplicitJudgments.ExplicitJudgments
  CertificateTraversalCost.CertificateTraversalCost CertificateEqualityCost.CertificateEqualityCost
  CertificateLookupCost.CertificateLookupCost CertificatePacketCost.CertificatePacketCost
  CertificateProductCost.CertificateProductCost.

Record TypingData n := { data_term:Certificate n; data_rank:nat; data_classifier:Certificate n }.
Arguments data_term {n} _.
Arguments data_rank {n} _.
Arguments data_classifier {n} _.
Record EqualityData n := { data_left:Certificate n; data_right:Certificate n;
  data_equality_rank:nat; data_equality_classifier:Certificate n }.
Arguments data_left {n} _.
Arguments data_right {n} _.
Arguments data_equality_rank {n} _.
Arguments data_equality_classifier {n} _.
Definition ContextData n := Fin n->(nat*Certificate n)*nat.
Definition empty_data : ContextData 0 :=fun i=>match i with end.
Definition extend_data {n} (H:ContextData n) a p : ContextData(S n) :=fun i=>
  fin_match (fun _ : unit=>let r:=rename_certificate_run p (fun k=>(fsucc k,1)) in
      ((a,fst r),1+snd r))
    (fun j _=>let qr:=H j in let r:=rename_certificate_run(snd(fst qr))(fun k=>(fsucc k,1))in
      ((fst(fst qr),fst r),1+snd qr+snd r)) i tt.
Definition unused_typing n := {|data_term:=@SortRule n 0;data_rank:=0;data_classifier:=SortRule 0|}.
Definition unused_equality n := {|data_left:=@SortRule n 0;data_right:=SortRule 0;
  data_equality_rank:=0;data_equality_classifier:=SortRule 0|}.

Fixpoint evidence_run {n G t u A} (d:@equal n G t u A) : EqualityCode n*nat :=
  match d with
  | equal_reflexive _ t _ _ =>(Refl t,1)
  | equal_symmetric _ _ _ _ e =>build1 Symmetry(evidence_run e)
  | equal_transitive _ _ _ _ _ e f =>build2 Transitivity(evidence_run e)(evidence_run f)
  | equal_beta _ A _ t u _ _ _ _ _ _ =>(Reduce(Contract A t u),2)
  | equal_product _ _ _ _ _ _ _ e f =>compose_run CertificateCongruenceCost.product_run(evidence_run e)(evidence_run f)
  | equal_lambda _ _ _ _ _ _ _ _ e f _ =>compose_run CertificateCongruenceCost.lambda_run(evidence_run e)(evidence_run f)
  | equal_application _ _ _ _ _ _ _ e f =>compose_run CertificateCongruenceCost.application_run(evidence_run e)(evidence_run f)
  | equal_conversion _ _ _ _ _ _ e _ =>build1(fun x=>x)(evidence_run e)
  end.

Fixpoint context_run {n G}(d:@wf n G) : ContextData n*nat
with typing_run {n G t A}(d:@typ n G t A) : (ContextData n*TypingData n)*nat
with equality_run {n G t u A}(d:@equal n G t u A) : (ContextData n*EqualityData n)*nat.
Proof.
  - destruct d as [|n G A a d].
    + exact(empty_data,1).
    + destruct(typing_run _ _ _ _ d)as[[H P]c].
      exact(extend_data H a(data_term P),1+c).
  - destruct d as [n G i d|n G i d|n G A B a b d e|n G A B t a b d e h|
      n G A B f u d e|n G t A B a d e].
    + destruct(context_run _ _ d)as[H c].
      exact((H,{|data_term:=SortRule i;data_rank:=0;data_classifier:=SortRule 0|}),4+c).
    + destruct(context_run _ _ d)as[H c].
      pose(q:=H i);pose(v:=variable_run G i).
      exact((H,{|data_term:=fst v;data_rank:=fst(fst q);data_classifier:=snd(fst q)|}),3+c+snd q+snd v).
    + destruct(typing_run _ _ _ _ d)as[[H P]c],(typing_run _ _ _ _ e)as[[H' Q]c'].
      exact((H,{|data_term:=ProductRule A B a b(data_term P)(data_term Q);
        data_rank:=0;data_classifier:=SortRule(Nat.max(S a)b)|}),6+c+c').
    + destruct(typing_run _ _ _ _ d)as[[H P]c],(typing_run _ _ _ _ e)as[[H' Q]c'],
        (typing_run _ _ _ _ h)as[[H'' R]c''].
      exact((H,{|data_term:=AbstractionRule A t B a(data_term P)(data_term R);
        data_rank:=Nat.max(S a)b;data_classifier:=ProductRule A B a b(data_term P)(data_term Q)|}),6+c+c'+c'').
    + destruct(typing_run _ _ _ _ d)as[[H P]c],(typing_run _ _ _ _ e)as[[H' Q]c'].
      destruct(product_run(data_classifier P))as[parts pc].
      destruct parts as[parts|].
      * pose(r:=substitution_run G(codomain_certificate parts)(data_term Q)u).
        exact((H,{|data_term:=ApplicationRule f u A B(data_term P)(data_term Q);
          data_rank:=codomain_rank parts;data_classifier:=fst r|}),4+c+c'+pc+snd r).
      * exact((H,unused_typing n),1+c+c'+pc).
    + destruct(typing_run _ _ _ _ d)as[[H P]c],(equality_run _ _ _ _ _ e)as[[H' Q]c'].
      pose(r:=evidence_run e).
      exact((H,{|data_term:=ConversionRule t A B a(data_term P)(data_right Q)(fst r);
        data_rank:=a;data_classifier:=data_right Q|}),3+c+c'+snd r).
  - destruct d as [n G t A d|n G t u A d|n G t u v A d e|
      n G A B t u a b d e h k|n G A A' B B' a b d e|
      n G A A' B t t' a b d e h|n G A B f f' u u' d e|
      n G t u A B a d e].
    + destruct(typing_run _ _ _ _ d)as[[H P]c].
      exact((H,{|data_left:=data_term P;data_right:=data_term P;data_equality_rank:=data_rank P;
        data_equality_classifier:=data_classifier P|}),2+c).
    + destruct(equality_run _ _ _ _ _ d)as[[H P]c].
      exact((H,{|data_left:=data_right P;data_right:=data_left P;data_equality_rank:=data_equality_rank P;
        data_equality_classifier:=data_equality_classifier P|}),2+c).
    + destruct(equality_run _ _ _ _ _ d)as[[H P]c],(equality_run _ _ _ _ _ e)as[[H' Q]c'].
      exact((H,{|data_left:=data_left P;data_right:=data_right Q;data_equality_rank:=data_equality_rank P;
        data_equality_classifier:=data_equality_classifier P|}),2+c+c').
    + destruct(typing_run _ _ _ _ d)as[[H P]c],(typing_run _ _ _ _ e)as[[H' Q]c'],
        (typing_run _ _ _ _ h)as[[H'' R]c''],(typing_run _ _ _ _ k)as[[H''' S]c'''].
      pose(right:=substitution_run G(data_term R)(data_term S)u).
      pose(form:=substitution_run G(data_term Q)(data_term S)u).
      exact((H,{|data_left:=ApplicationRule(lam A t)u A B
          (AbstractionRule A t B a(data_term P)(data_term R))(data_term S);
        data_right:=fst right;data_equality_rank:=b;data_equality_classifier:=fst form|}),6+c+c'+c''+c'''+snd right+snd form).
    + destruct(equality_run _ _ _ _ _ d)as[[H P]c],(equality_run _ _ _ _ _ e)as[[H' Q]c'].
      pose(er:=evidence_run d);pose(body:=binder_run G A A' a(data_left P)(fst er)(data_right Q)).
      exact((H,{|data_left:=ProductRule A B a b(data_left P)(data_left Q);
        data_right:=ProductRule A' B' a b(data_right P)(fst body);
        data_equality_rank:=0;data_equality_classifier:=SortRule(Nat.max(S a)b)|}),6+c+c'+snd er+snd body).
    + destruct(equality_run _ _ _ _ _ d)as[[H P]c],(equality_run _ _ _ _ _ e)as[[H' Q]c'],
        (typing_run _ _ _ _ h)as[[H'' R]c''].
      pose(er:=evidence_run d);pose(body:=binder_run G A A' a(data_left P)(fst er)(data_right Q)).
      pose(eq:=CertificateCongruenceCost.product_run(Symmetry(fst er))(Refl B)).
      pose(form:=ProductRule A B a b(data_left P)(data_term R)).
      exact((H,{|data_left:=AbstractionRule A t B a(data_left P)(data_left Q);
        data_right:=ConversionRule(lam A' t')(Π A' B)(Π A B)(Nat.max(S a)b)
          (AbstractionRule A' t' B a(data_right P)(fst body))form(fst eq);
        data_equality_rank:=Nat.max(S a)b;data_equality_classifier:=form|}),12+c+c'+c''+snd er+snd body+snd eq).
    + destruct(equality_run _ _ _ _ _ d)as[[H P]c],(equality_run _ _ _ _ _ e)as[[H' Q]c'].
      destruct(product_run(data_equality_classifier P))as[parts pc];destruct parts as[parts|].
      * pose(form:=substitution_run G(codomain_certificate parts)(data_left Q)u).
        pose(er:=evidence_run e);pose(eq:=equal_substitution_run B(Symmetry(fst er))).
        pose(leftT:=substCosted B u);pose(rightT:=substCosted B u').
        exact((H,{|data_left:=ApplicationRule f u A B(data_left P)(data_left Q);
          data_right:=ConversionRule(app f' u')(fst rightT)(fst leftT)(codomain_rank parts)
            (ApplicationRule f' u' A B(data_right P)(data_right Q))(fst form)(fst eq);
          data_equality_rank:=codomain_rank parts;data_equality_classifier:=fst form|}),8+c+c'+pc+snd form+snd er+snd eq+snd leftT+snd rightT).
      * exact((H,unused_equality n),1+c+c'+pc).
    + destruct(equality_run _ _ _ _ _ d)as[[H P]c],(equality_run _ _ _ _ _ e)as[[H' Q]c'].
      pose(er:=evidence_run e).
      exact((H,{|data_left:=ConversionRule t A B a(data_left P)(data_right Q)(fst er);
        data_right:=ConversionRule u A B a(data_right P)(data_right Q)(fst er);
        data_equality_rank:=a;data_equality_classifier:=data_right Q|}),4+c+c'+snd er).
Defined.

End ExplicitCompilerExecution.
Print Assumptions ExplicitCompilerExecution.typing_run.

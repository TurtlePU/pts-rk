(** Total instrumentation of the ORIGINAL six-rule source producer.
    Every option result is retained, without source checking or typing premises.
    The existing finite call-tree codec is reused: source frames begin with
    GExtend and contain their rule, scope, literal context/certificate and
    optional output. Worker histories are embedded unchanged. Conversion
    executes only its subject child; its other finite fields are stored data.

    Siblings use declared eager evaluation. Formation charges reuse the
    existing literal-scan model; recording/encoding fields is measured as data
    volume, not charged as serialization time or machine bit runtime. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import StructuralCodes NativeProofCodes
  CertificateSerialization ContextLookupCodes PositiveNormalizationCertificates
  PositiveNormalizationSerialization PositiveNormalizationSourceCoverage
  PositiveNormalizationExecutionTrace PositiveNormalizationExecutionAccounting
  PositiveNormalizationExecution.
Import ListNotations.

Module PositiveNormalizationSourceExecution.
Import NativeProofCodes.NativeProofCodes
  PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationSerialization.PositiveNormalizationSerialization
  PositiveNormalizationSourceCoverage.PositiveNormalizationSourceCoverage
  PositiveNormalizationExecutionTrace.PositiveNormalizationExecutionTrace
  PositiveNormalizationExecutionAccounting.PositiveNormalizationExecutionAccounting
  PositiveNormalizationExecution.PositiveNormalizationExecution.

Definition source_tag {n}(p:Certificate n) : tag :=
 match p with
 | SortRule _=>CSort |VariableRule _ _=>CVar
 | ProductRule _ _ _ _ _ _=>CProduct
 | AbstractionRule _ _ _ _ _ _=>CAbstraction
 | ApplicationRule _ _ _ _ _ _=>CApplication
 | ConversionRule _ _ _ _ _ _ _=>CConversion
 end.
Fixpoint context_scan {n}(G:Ctx nat n) : nat :=
 match G with
 | ε=>1 |D & A=>1+context_scan D+literalScanCost A
 end.
Definition formation_charge {n}(G:Ctx nat n)(P:Term nat n) :=
 2+context_scan G+literalScanCost P+nodes P.

Definition source_fields {n}(G:Ctx nat n)(p:Certificate n) out extra :=
 [Atom GExtend;Atom(source_tag p);encode_nat n;
  ContextLookupCodes.ContextLookupCodes.encode_ctx G;
  encode_certificate p;optional encodeN out]++extra.
Definition source_frame {n}(G:Ctx nat n)(p:Certificate n) out local cs extra :=
 wrap NormalCall(source_fields G p out extra)out local cs.

Theorem source_frame_resource n(G:Ctx nat n)(p:Certificate n)out local cs extra :
 run_resource encodeN(source_frame G p out local cs extra)=
 3+local+code_size(encode_nat n)+
 code_size(ContextLookupCodes.ContextLookupCodes.encode_ctx G)+
 code_size(encode_certificate p)+2*output_size encodeN out+
 fields_volume extra+children_resource cs.
Proof.
 unfold source_frame,source_fields;rewrite wrap_resource,fields_volume_app.
 unfold optional;cbn[fields_volume fold_right code_size].
 rewrite output_encoding_size;lia.
Qed.

Fixpoint produce_run {n}(G:Ctx nat n)(p:Certificate n){struct p}:run NCert :=
 match p in Certificate k return Ctx nat k->run NCert with
 | SortRule i=>fun G=>source_frame G(SortRule i)(Some(NAtomic ASort))0[][]
 | VariableRule i A=>fun G=>source_frame G(VariableRule i A)(Some(NAtomic AVar))0[][]
 | ProductRule A B a b p q=>fun G=>
     let x:=produce_run G p in let y:=produce_run(G & A)q in
     source_frame G(ProductRule A B a b p q)
       (pair_out(fun dp dq=>NAtomic(AProduct dp dq))(outcome x)(outcome y))
       0[child x;child y][]
 | AbstractionRule A t B r p q=>fun G=>
     let x:=produce_run G p in let y:=produce_run(G & A)q in
     source_frame G(AbstractionRule A t B r p q)
       (pair_out NLambda(outcome x)(outcome y))0[child x;child y][]
 | @ApplicationRule k f u A B p q=>fun G=>
     let x:=produce_run G p in let y:=produce_run G q in
     match outcome x,outcome y with
     | Some df,Some du=>
         let stage:=formation_budget G(Π A B)in
         let z:=apply_run stage k df f u du in
         source_frame G(ApplicationRule f u A B p q)(outcome z)
           (formation_charge G(Π A B))[child x;child y;child z][encode_nat stage]
     | _,_=>source_frame G(ApplicationRule f u A B p q)None 0[child x;child y][]
     end
 | ConversionRule t A B r p q e=>fun G=>
     let x:=produce_run G p in
     source_frame G(ConversionRule t A B r p q e)(outcome x)0[child x][]
 end G.

Theorem produce_run_erasure n(p:Certificate n) :
 forall G,outcome(produce_run G p)=produce G p.
Proof.
 induction p as[k i|k i A|k A B a b p IHp q IHq|
   k A t B r p IHp q IHq|k f u A B p IHp q IHq|
   k t A B r p IHp q IHq e];intro G;
 cbn[produce_run produce source_frame wrap outcome].
 - reflexivity.
 - reflexivity.
 - now rewrite IHp,IHq.
 - now rewrite IHp,IHq.
 - rewrite IHp,IHq.
   destruct(produce G p)as[df|];destruct(produce G q)as[du|];try reflexivity.
   apply apply_run_erasure.
 - apply IHp.
Qed.

(** The converted classifier/equality fields remain recorded, but no recursive
    production call is made for them. *)
Theorem conversion_one_child n(G:Ctx nat n)t A B r p q e :
 execution(produce_run G(ConversionRule t A B r p q e))=
 Call NormalCall(source_fields G(ConversionRule t A B r p q e)
   (outcome(produce_run G p))[])[execution(produce_run G p)] /\
 primitive_charge(produce_run G(ConversionRule t A B r p q e))=
 primitive_charge(produce_run G p).
Proof. cbn[produce_run source_frame wrap execution primitive_charge child map fst snd fold_right];split;[reflexivity|lia]. Qed.

Corollary source_execution_roundtrip n(G:Ctx nat n)(p:Certificate n) :
 decode_history(encode_history(execution(produce_run G p)))=
 Some(execution(produce_run G p)).
Proof. apply history_roundtrip. Qed.
Corollary source_execution_code_bound n(G:Ctx nat n)(p:Certificate n) :
 code_size(encode_history(execution(produce_run G p)))<
 6*run_resource encodeN(produce_run G p).
Proof. apply encoded_resource_bound. Qed.

End PositiveNormalizationSourceExecution.
Print Assumptions PositiveNormalizationSourceExecution.source_frame_resource.
Print Assumptions PositiveNormalizationSourceExecution.produce_run_erasure.
Print Assumptions PositiveNormalizationSourceExecution.conversion_one_child.
Print Assumptions PositiveNormalizationSourceExecution.source_execution_roundtrip.
Print Assumptions PositiveNormalizationSourceExecution.source_execution_code_bound.

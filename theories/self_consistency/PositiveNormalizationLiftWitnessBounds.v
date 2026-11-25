(** Bounded external realization of the existing native joint checking/lift
    constructors. Every witness below is built by the literal constructor
    application used by LiftRealization, including its raw substitution square.
    The bound counts original annotated PTS syntax. No native checking witness,
    accepted Boolean answer, or internally admitted operation table is supplied. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks DefEq.
From PTSrk.NormalizationComplexity Require Import Bounds.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRStructural.
From PTSrk.SelfConsistency Require Import StructuralCodes CodeSubstitution
 PositiveNormalizationLiftTrace PositiveNormalizationTraceAgreement
 PositiveNormalizationSerialization PositiveNormalizationSubstitutionBounds
 PositiveNormalizationLiftRealization PositiveNormalizationCheckingBounds
 PositiveNormalizationNativeDataBounds PositiveNormalizationNativeOperationBounds
 PositiveNormalizationSyntaxBounds PositiveNormalizationPeakEnvelope
 ResourceSourceLiftRealization ResourceSourceSubstitutionRealization
 ResourceAnalysisShift NamedBeta NamedTemplates.
Import ListNotations.
Module PositiveNormalizationLiftWitnessBounds.
Import CommonCodes Core Structural
 PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace
 PositiveNormalizationLiftTrace.PositiveNormalizationLiftTrace
 PositiveNormalizationCertificates.PositiveNormalizationCertificates
 PositiveNormalizationTraceAgreement.PositiveNormalizationTraceAgreement
 PositiveNormalizationSerialization.PositiveNormalizationSerialization
 PositiveNormalizationSubstitutionBounds.PositiveNormalizationSubstitutionBounds
 PositiveNormalizationLiftRealization.PositiveNormalizationLiftRealization
 PositiveNormalizationCheckingBounds.PositiveNormalizationCheckingBounds
 PositiveNormalizationNativeDataBounds.PositiveNormalizationNativeDataBounds
 PositiveNormalizationNativeOperationBounds.PositiveNormalizationNativeOperationBounds
 PositiveNormalizationSyntaxBounds.PositiveNormalizationSyntaxBounds
 PositiveNormalizationPeakEnvelope.PositiveNormalizationPeakEnvelope.

Definition lift_constructor_weight := terms_weight(map constructor rules).
Definition point_weight := encodingSize(pt true)+encodingSize(pt false).
Definition lift_checking_frame s := 100*(1+lift_constructor_weight+point_weight+
 field_cap s+binary_budget s+S s*index_frame s+lift_budget s+substitution_budget s).
Definition lift_checking_budget k s := k*lift_checking_frame(checking_cap k s).

Lemma lift_constructor_bound r : encodingSize(constructor r)<=lift_constructor_weight.
Proof.
 apply term_in_weight;apply in_map.
 destruct r;cbn[rules In];auto 12.
Qed.
Lemma point_bound b : encodingSize(pt b)<=point_weight.
Proof. destruct b;unfold point_weight;lia. Qed.
Lemma lift_checking_frame_mono s t : s<=t -> lift_checking_frame s<=lift_checking_frame t.
Proof.
 intro H;pose proof(binary_budget_mono s t H);pose proof(index_frame_mono s t H).
 pose proof(lift_budget_mono s t H);pose proof(substitution_budget_mono s t H).
 unfold lift_checking_frame,field_cap;nia.
Qed.
Lemma lift_checking_budget_mono k l s t : k<=l -> s<=t ->
 lift_checking_budget k s<=lift_checking_budget l t.
Proof.
 intros HK HS;assert(HC:checking_cap k s<=checking_cap l t).
 { unfold checking_cap;apply peak_cap_mono;lia. }
 pose proof(lift_checking_frame_mono _ _ HC);unfold lift_checking_budget;nia.
Qed.
Lemma numeric_rename_size n(t:Term nat n)m k(xi:Fin n->Fin m) : Numeric k xi ->
 encodingSize(rename xi t)<=2*encodingSize t.
Proof.
 intro H;pose proof(encoding_rename n t m xi 1)as HR.
 assert(HI:forall i,indexSize(xi i)<=indexSize i+1).
 { intro i;pose proof(fin_number_indexSize _ i);pose proof(fin_number_indexSize _ (xi i)).
   pose proof(shift_index_size k(fin_number i));specialize(H i);change(StructuralCodes.fin_number(xi i)=ResourceAnalysisShift.ResourceAnalysisShift.shift_index k(StructuralCodes.fin_number i))in H;rewrite ?structural_fin_number in *;lia. }
 specialize(HR HI);pose proof(nodes_encoding n t);nia.
Qed.
Lemma qt_size n(t:Term nat n)s : encodingSize t<=s -> encodingSize(qt t)<=field_cap s.
Proof. apply quote_term_field. Qed.
Lemma qt_renamed_size n(t:Term nat n)m k(xi:Fin n->Fin m)s : Numeric k xi ->
 encodingSize t<=s -> encodingSize(qt(rename xi t))<=field_cap s.
Proof.
 intros HN HT;unfold qt;rewrite <-(shifted_rename n t m k xi HN).
 now apply quote_shifted_field.
Qed.
Lemma qn_size k s : k<=s -> encodingSize(qn k)<=field_cap s.
Proof. intro H;apply quote_nat_field;lia. Qed.
Lemma qN_size d s : normal_size d<=s -> encodingSize(qN d)<=field_cap s.
Proof. intro H;pose proof(quote_size(encodeN d));unfold qN,normal_size,field_cap in *;nia. Qed.
Lemma qA_size d s : atomic_size d<=s -> encodingSize(qA d)<=field_cap s.
Proof. intro H;pose proof(quote_size(encodeA d));unfold qA,atomic_size,field_cap in *;nia. Qed.
Lemma qW_size d s : step_size d<=s -> encodingSize(qW d)<=field_cap s.
Proof. intro H;pose proof(quote_size(encodeW d));unfold qW,step_size,field_cap in *;nia. Qed.

Local Opaque lift_constructor_weight point_weight.

Local Opaque PositiveNormalizationLiftTrace.PositiveNormalizationLiftTrace.trace
 PositiveNormalizationLiftTrace.PositiveNormalizationLiftTrace.constructor
 GuardedTables.GuardedTables.point.

Ltac lift_setup K s :=
 let C:=fresh "C"in set(C:=checking_cap K s);
 assert(HC:s<=C)by(apply checking_cap_input);
 assert(HP:primitive_envelope s<=C)by(apply checking_cap_local);
 assert(HPP:primitive_envelope(primitive_envelope s)<=C)by
 (unfold C,checking_cap;apply peak_cap_two_local;unfold normal_size,atomic_size,step_size;apply code_size_positive);
 pose proof(primitive_envelope_inflation s)as HInfl;
 pose proof(primitive_envelope_inflation(primitive_envelope s))as HInfl2;
 assert(HLinear:8*s+8<=primitive_envelope s)by(unfold primitive_envelope;cbn[Nat.pow];nia);
 assert(HLinear2:8*primitive_envelope s+8<=primitive_envelope(primitive_envelope s))by
 (unfold primitive_envelope at 2;cbn[Nat.pow];nia).

Ltac lift_child IH mm kk xx HX h Hh HB J :=
 lazymatch goal with C:=checking_cap ?K ?s|-_=>
 destruct(IH mm kk xx HX (primitive_envelope s)
   ltac:(lia) ltac:(cbn[encodingSize]in *;lia)
   ltac:(unfold normal_size,atomic_size,step_size in *;cbn[encodeN encodeA encodeW code_size]in *;lia))as[h[Hh HB]];
 let HCJ:=fresh "HCJ"in
 assert(HCJ:checking_cap J(primitive_envelope s)<=C)by
 (unfold C;apply checking_cap_child;unfold normal_size,atomic_size,step_size;
 cbn[encodeN encodeA encodeW code_size];lia);
 let HFJ:=fresh "HFJ"in pose proof(lift_checking_frame_mono _ _ HCJ)as HFJ;
 unfold lift_checking_budget in HB;
 let HB':=fresh HB in assert(HB':encodingSize h<=J*lift_checking_frame C)by nia
 end.

Ltac bounded_field term B tac :=
 let z:=fresh "field_size"in let E:=fresh "Efield"in
 remember(encodingSize term)as z eqn:E in|-*;
 assert(z<=B)by(rewrite E;tac);clear E.
Ltac size_fields C :=
 repeat match goal with
 | |- context[encodingSize(qt ?t)] =>
   bounded_field(qt t)(field_cap C)ltac:(first[
    eapply qt_renamed_size;[eassumption|cbn[encodingSize]in *;lia]|
    eapply qt_renamed_size;[apply weak_numeric;eassumption|cbn[encodingSize]in *;lia]|
    apply qt_size;cbn[encodingSize]in *;lia])
 | |- context[encodingSize(qn ?k)] => bounded_field(qn k)(field_cap C)ltac:(apply qn_size;rewrite ?structural_fin_number;lia)
 | |- context[encodingSize(qN ?d)] => bounded_field(qN d)(field_cap C)ltac:(apply qN_size;
    unfold normal_size,atomic_size,step_size in *;cbn[encodeN encodeA encodeW code_size]in *;lia)
 | |- context[encodingSize(qA ?d)] => bounded_field(qA d)(field_cap C)ltac:(apply qA_size;
    unfold normal_size,atomic_size,step_size in *;cbn[encodeN encodeA encodeW code_size]in *;lia)
 | |- context[encodingSize(qW ?d)] => bounded_field(qW d)(field_cap C)ltac:(apply qW_size;
    unfold normal_size,atomic_size,step_size in *;cbn[encodeN encodeA encodeW code_size]in *;lia)
 | |- context[encodingSize(pt ?b)] => bounded_field(pt b)point_weight ltac:(apply point_bound)
 end.
Ltac size_operations C :=
 repeat match goal with
 | |- context[encodingSize(ResourceSourceLiftBinaryRealization.ResourceSourceLiftBinaryRealization.natural_successor_witness ?k)] =>
   bounded_field(ResourceSourceLiftBinaryRealization.ResourceSourceLiftBinaryRealization.natural_successor_witness k)
    (binary_budget C)ltac:(eapply Nat.le_trans;[apply natural_successor_witness_size|apply binary_budget_mono;lia])
 | |- context[encodingSize(ResourceSourceLiftBinaryRealization.ResourceSourceLiftBinaryRealization.natural_witness ?k)] =>
   bounded_field(ResourceSourceLiftBinaryRealization.ResourceSourceLiftBinaryRealization.natural_witness k)
    (binary_budget C)ltac:(eapply Nat.le_trans;[apply natural_witness_size|apply binary_budget_mono;lia])
 | |- context[encodingSize(ResourceSourceLiftIndexRealization.ResourceSourceLiftIndexRealization.witness ?k ?i)] =>
   bounded_field(ResourceSourceLiftIndexRealization.ResourceSourceLiftIndexRealization.witness k i)
    (S C*index_frame C)ltac:(pose proof(index_witness_size k i C ltac:(lia)ltac:(rewrite ?structural_fin_number;lia));nia)
 | |- context[encodingSize(ResourceSourceLiftRealization.ResourceSourceLiftRealization.witness ?k ?t)] =>
   bounded_field(ResourceSourceLiftRealization.ResourceSourceLiftRealization.witness k t)
    (lift_budget C)ltac:(apply lift_witness_uniform;[lia|cbn[encodingSize]in *;lia])
 | |- context[encodingSize(ResourceSourceSubstitutionRealization.ResourceSourceSubstitutionRealization.witness ?k ?u ?t)] =>
   bounded_field(ResourceSourceSubstitutionRealization.ResourceSourceSubstitutionRealization.witness k u t)
    (substitution_budget C)ltac:(apply substitution_witness_uniform;cbn[encodingSize]in *;lia)
 end.
Ltac retain_local_bounds C :=
 repeat match goal with
 | H:encodingSize _<=lift_constructor_weight|-_=>revert H
 | H:encodingSize _<= ?j*lift_checking_frame C|-_=>revert H
 | H:_<=field_cap C|-_=>revert H
 | H:_<=point_weight|-_=>revert H
 | H:_<=binary_budget C|-_=>revert H
 | H:_<=S C*index_frame C|-_=>revert H
 | H:_<=lift_budget C|-_=>revert H
 | H:_<=substitution_budget C|-_=>revert H
 end;
 clearbody C;clear - C;intros.
Ltac finish_size r :=
 lazymatch goal with C:=checking_cap ?K ?s|-_=>
 rewrite apply_spine_size;cbn[terms_weight fold_right length];
 pose proof(lift_constructor_bound r);
 size_fields C;size_operations C;
 unfold lift_checking_budget;fold C;
 retain_local_bounds C;
 unfold normal_size,atomic_size,step_size in *;
 cbn[encodeN encodeA encodeW code_size]in *;
 unfold lift_checking_frame in *;nia
 end.

Theorem bounded_trace_lift_realization :
 (forall n t d b, NTrace n t d b -> forall m k(xi:Fin n->Fin m),Numeric k xi ->
   forall s,k<=s -> encodingSize t<=s -> normal_size d<=s ->
   exists h,Typed ε h(NAt false(qn k)(qt t)(qt(rename xi t))(qN d)(pt b)) /\
   encodingSize h<=lift_checking_budget(normal_size d)s) /\
 (forall n t d b, ATrace n t d b -> forall m k(xi:Fin n->Fin m),Numeric k xi ->
   forall s,k<=s -> encodingSize t<=s -> atomic_size d<=s ->
   exists h,Typed ε h(NAt true(qn k)(qt t)(qt(rename xi t))(qA d)(pt b)) /\
   encodingSize h<=lift_checking_budget(atomic_size d)s) /\
 (forall n t d v b, WTrace n t d v b -> forall m k(xi:Fin n->Fin m),Numeric k xi ->
   forall s,k<=s -> encodingSize t<=s -> step_size d<=s ->
   exists h,Typed ε h(WAt(qn k)(qt t)(qt(rename xi t))(qW d)(qt v)(qt(rename xi v))(pt b)) /\
   encodingSize h<=lift_checking_budget(step_size d)s).
Proof.
 apply traces_induction.
 - intros n t a e H IH m k xi HX s HK HT HD;lift_setup(normal_size(NAtomic a))s.
   lift_child IH m k xi HX h Hh HB (atomic_size a).
   eexists;split.
   + eapply build with(r:=n_atomic)(args:=[qn k;qt t;qt(rename xi t);qA a;pt e;h]);
     [fill_spine|finish_result].
   + finish_size n_atomic.
 - intros n A b da db ea eb HA IHA HB IHB m k xi HX s HK HT HD.
   lift_setup(normal_size(NLambda da db))s.
   lift_child IHA m k xi HX ha Hha HBa (normal_size da).
   lift_child IHB(S m)(S k)(weak xi)(weak_numeric n m k xi HX)hb Hhb HBb (normal_size db).
   eexists;split.
   + eapply normalize_N;try apply BranchingCarrier.BranchingCarrier.quote_typed.
     eapply build with(r:=n_lambda)(args:=[qn k;qn(S k);qt A;qt(rename xi A);
      qt b;qt(rename(weak xi)b);qN da;qN db;pt ea;pt eb;
      ResourceSourceLiftBinaryRealization.ResourceSourceLiftBinaryRealization.natural_successor_witness k;ha;hb]);
      [fill_spine|finish_result].
   + finish_size n_lambda.
 - intros n t v w q ew eq HW IHW HQ IHQ m k xi HX s HK HT HD.
   lift_setup(normal_size(NExpand w q))s.
   pose proof(actual_target_bound n t w v s HT(proj1(wtrace_agreement _ _ _ _ _ HW)))as HV.
   lift_child IHW m k xi HX hw Hhw HBw (step_size w).
   lift_child IHQ m k xi HX hq Hhq HBq (normal_size q).
   eexists;split.
   + eapply normalize_N;try apply BranchingCarrier.BranchingCarrier.quote_typed.
     eapply build with(r:=n_expand)(args:=[qn k;qt t;qt(rename xi t);qW w;
      qt v;qt(rename xi v);qN q;pt ew;pt eq;hw;hq]);[fill_spine|finish_result].
   + finish_size n_expand.
 - intros n r m k xi HX s HK HT HD;lift_setup(atomic_size ASort)s.
   cbn[encodingSize]in HT.
   eexists;split.
   + eapply build with(r:=a_sort)(args:=[qn k;qn r;
      ResourceSourceLiftBinaryRealization.ResourceSourceLiftBinaryRealization.natural_witness r]);
      [fill_spine|finish_result].
   + finish_size a_sort.
 - intros n i m k xi HX s HK HT HD;lift_setup(atomic_size AVar)s.
   pose proof(fin_number_indexSize _ i);pose proof(shift_index_size k(fin_number i));pose proof(HX i)as HXi.
   change(StructuralCodes.fin_number(xi i)=ResourceAnalysisShift.ResourceAnalysisShift.shift_index k(StructuralCodes.fin_number i))in HXi.
   rewrite ?structural_fin_number in *.
   cbn[encodingSize]in HT.
   assert(HI:Typed ε(ResourceSourceLiftIndexRealization.ResourceSourceLiftIndexRealization.witness k(fin_number i))
    (ResourceSourceLiftIndexRealization.ResourceSourceLiftIndexRealization.At(qn k)(qn(fin_number i))(qn(fin_number(xi i))))).
   { unfold qn;rewrite HX;apply ResourceSourceLiftIndexRealization.ResourceSourceLiftIndexRealization.witness_typed. }
   eexists;split.
   + eapply build with(r:=a_variable)(args:=[qn k;qn(fin_number i);qn(fin_number(xi i));
      ResourceSourceLiftIndexRealization.ResourceSourceLiftIndexRealization.witness k(fin_number i)]);
      [fill_spine|finish_result].
   + finish_size a_variable.
 - intros n A B da db ea eb HA IHA HB IHB m k xi HX s HK HT HD.
   lift_setup(atomic_size(AProduct da db))s.
   lift_child IHA m k xi HX ha Hha HBa (normal_size da).
   lift_child IHB(S m)(S k)(weak xi)(weak_numeric n m k xi HX)hb Hhb HBb (normal_size db).
   eexists;split.
   + eapply normalize_N;try apply BranchingCarrier.BranchingCarrier.quote_typed.
     eapply build with(r:=a_product)(args:=[qn k;qn(S k);qt A;qt(rename xi A);
      qt B;qt(rename(weak xi)B);qN da;qN db;pt ea;pt eb;
      ResourceSourceLiftBinaryRealization.ResourceSourceLiftBinaryRealization.natural_successor_witness k;ha;hb]);
      [fill_spine|finish_result].
   + finish_size a_product.
 - intros n f u df du ef eu HF IHF HU IHU m k xi HX s HK HT HD.
   lift_setup(atomic_size(AApplication df du))s.
   lift_child IHF m k xi HX hf Hhf HBf (atomic_size df).
   lift_child IHU m k xi HX hu Hhu HBu (normal_size du).
   eexists;split.
   + eapply normalize_N;try apply BranchingCarrier.BranchingCarrier.quote_typed.
     eapply build with(r:=a_application)(args:=[qn k;qt f;qt(rename xi f);qt u;qt(rename xi u);
      qA df;qN du;pt ef;pt eu;hf;hu]);[fill_spine|finish_result].
   + finish_size a_application.
 - intros n i m k xi HX s HK HT HD;lift_setup(atomic_size ASort)s.
   pose proof(fin_number_indexSize _ i);pose proof(shift_index_size k(fin_number i));pose proof(HX i)as HXi.
   change(StructuralCodes.fin_number(xi i)=ResourceAnalysisShift.ResourceAnalysisShift.shift_index k(StructuralCodes.fin_number i))in HXi.
   rewrite ?structural_fin_number in *.
   cbn[encodingSize]in HT.
   assert(HI:Typed ε(ResourceSourceLiftIndexRealization.ResourceSourceLiftIndexRealization.witness k(fin_number i))
    (ResourceSourceLiftIndexRealization.ResourceSourceLiftIndexRealization.At(qn k)(qn(fin_number i))(qn(fin_number(xi i))))).
   { unfold qn;rewrite HX;apply ResourceSourceLiftIndexRealization.ResourceSourceLiftIndexRealization.witness_typed. }
   eexists;split.
   + eapply build with(r:=a_sort_variable_mismatch)(args:=[qn k;qn(fin_number i);qn(fin_number(xi i));
      ResourceSourceLiftIndexRealization.ResourceSourceLiftIndexRealization.witness k(fin_number i)]);
      [fill_spine|finish_result].
   + finish_size a_sort_variable_mismatch.
 - intros n A b u da du ea eu HA IHA HU IHU m k xi HX s HK HT HD.
   lift_setup(step_size(WBeta da du))s.
   pose proof(actual_target_bound n(app(lam A b)u)(WBeta da du)(subst b u)s HT eq_refl)as HV.
   pose proof(numeric_rename_size(S n)b(S m)(S k)(weak xi)(weak_numeric n m k xi HX))as HRB.
   pose proof(numeric_rename_size n u m k xi HX)as HRU.
   lift_child IHA m k xi HX ha Hha HBa (normal_size da).
   lift_child IHU m k xi HX hu Hhu HBu (normal_size du).
   pose proof(source_lift_typed(S n)b(S m)(S k)(weak xi)(weak_numeric n m k xi HX))as HB.
   pose proof(source_lift_typed n(subst b u)m k xi HX)as HVT.
   pose proof(sub0_typed n u b)as HST.
   pose proof(sub0_typed m(rename xi u)(rename(weak xi)b))as HTT.
   rewrite <-rename_subst in HTT.
   eexists;split.
   + eapply normalize_W;try apply BranchingCarrier.BranchingCarrier.quote_typed.
     eapply build with(r:=w_beta)(args:=[qn k;qn(S k);qt A;qt(rename xi A);qt b;qt(rename(weak xi)b);
      qt u;qt(rename xi u);qt(subst b u);qt(rename xi(subst b u));qN da;qN du;pt ea;pt eu;
      ResourceSourceLiftBinaryRealization.ResourceSourceLiftBinaryRealization.natural_successor_witness k;
      ResourceSourceLiftRealization.ResourceSourceLiftRealization.witness(S k)b;
      ResourceSourceSubstitutionRealization.ResourceSourceSubstitutionRealization.witness 0 u b;
      ResourceSourceSubstitutionRealization.ResourceSourceSubstitutionRealization.witness 0(rename xi u)(rename(weak xi)b);
      ResourceSourceLiftRealization.ResourceSourceLiftRealization.witness k(subst b u);ha;hu]);
      [fill_spine|finish_result].
   + finish_size w_beta.
 - intros n f u w v e HW IHW m k xi HX s HK HT HD.
   lift_setup(step_size(WFunction w))s.
   pose proof(actual_target_bound n f w v s ltac:(cbn[encodingSize]in HT;lia)
     (proj1(wtrace_agreement _ _ _ _ _ HW)))as HV.
   lift_child IHW m k xi HX hw Hhw HBw (step_size w).
   pose proof(source_lift_typed n u m k xi HX)as HU.
   eexists;split.
   + eapply build with(r:=w_function)(args:=[qn k;qt f;qt(rename xi f);qt u;qt(rename xi u);
      qW w;qt v;qt(rename xi v);pt e;
      ResourceSourceLiftRealization.ResourceSourceLiftRealization.witness k u;hw]);
      [fill_spine|finish_result].
   + finish_size w_function.
Qed.

Corollary bounded_ntrace_cutoff k n(t:Term nat(k+n))d b s :
 NTrace(k+n)t d b -> k<=s -> encodingSize t<=s -> normal_size d<=s ->
 exists h,Typed ε h(NAt false(qn k)(qt t)
  (qt(ResourceAnalysisShift.ResourceAnalysisShift.shift_term k n t))(qN d)(pt b)) /\
 encodingSize h<=lift_checking_budget(normal_size d)s.
Proof.
 intros H HK HT HD;apply(proj1 bounded_trace_lift_realization _ _ _ _ H (S k+n)k(@Context.wr k n));
 try assumption;intro i;apply ResourceAnalysisShift.ResourceAnalysisShift.wr_numbers.
Qed.

End PositiveNormalizationLiftWitnessBounds.
Print Assumptions PositiveNormalizationLiftWitnessBounds.numeric_rename_size.
Print Assumptions PositiveNormalizationLiftWitnessBounds.bounded_trace_lift_realization.
Print Assumptions PositiveNormalizationLiftWitnessBounds.bounded_ntrace_cutoff.

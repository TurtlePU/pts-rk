(** Actual standard witnesses for annotated source substitution. The current
    replacement is shifted under both binders; annotations are recursively
    substituted without consuming resource certificates. Output computation
    uses the constructor fold, rather than returning a supplied output index. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks DefEq AbstractRewriting.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
  DirectRStructural DirectREval.
From PTSrk.SelfConsistency Require Import StructuralCodes BranchingCarrier CodeSubstitution
  ResourceSourceLiftRealization ResourceSourceLiftBinaryRealization
  ResourceSubstitutionNativeUnselectedRealization ResourceSubstitutionTransform
  ResourceSubstitutionSplice ResourceAnalysisShift
  ResourceSourceSubstitution ResourceSourceSubstitutionConsumers NamedBeta NamedTemplates NamedAbstraction.
Import ListNotations.
Module ResourceSourceSubstitutionRealization.
Import CommonCodes Core Structural BranchingCarrier.BranchingCarrier
  ResourceSourceLiftBinaryRealization.ResourceSourceLiftBinaryRealization
  ResourceSourceSubstitution.ResourceSourceSubstitution.
Local Notation fin_number := StructuralCodes.fin_number.
Local Notation lower := ResourceSubstitutionSplice.ResourceSubstitutionSplice.lower_index.
Local Notation current := ResourceSubstitutionTransform.ResourceSubstitutionTransform.lift_term.

Definition point {n} k(v:Term nat n)i :=
 if Nat.eqb i k then encode_term v else var_code(lower k i).
Fixpoint substituted_code {m n} k(v:Term nat n)(M:Term nat m):code :=
 match M with
 |𝓤 r=>sort_code r
 |var i=>point k v(fin_number i)
 |Π A B=>pi_code(substituted_code k v A)(substituted_code(S k)(shift v)B)
 |lam A b=>lam_code(substituted_code k v A)(substituted_code(S k)(shift v)b)
 |app f x=>app_code(substituted_code k v f)(substituted_code k v x)
 end.
Lemma point_lift {n} k(v:Term nat n)i :
 lift_replacement(fun j=>Some(point k v j))i=Some(point(S k)(shift v)i).
Proof.
 destruct i as[|i];[reflexivity|].
 change((c<-Some(if i=?k then encode_term v else var_code(lower k i));;raw_rename S c)=
  Some(if i=?k then encode_term(shift v)else var_code(lower(S k)(S i)))).
 destruct(i=?k)eqn:E;cbn[bind].
 - apply raw_shift_encode.
 - apply Nat.eqb_neq in E.
   rewrite ResourceSubstitutionSplice.ResourceSubstitutionSplice.lower_index_succ by exact E.
   cbn[var_code raw_rename];rewrite nat_roundtrip;reflexivity.
Qed.
Theorem substituted_code_raw {m}(M:Term nat m) : forall n k(v:Term nat n) sigma,
 (forall i,sigma i=Some(point k v i)) ->
 raw_replace sigma(encode_term M)=Some(substituted_code k v M).
Proof.
 induction M;intros n0 k v sigma H;cbn[encode_term raw_replace substituted_code].
 - rewrite nat_roundtrip;reflexivity.
 - rewrite(IHM1 n0 k v sigma H);cbn[bind].
   rewrite(IHM2(S n0)(S k)(shift v)(lift_replacement sigma));[reflexivity|].
   intros[|i];[reflexivity|].
   change((c<-sigma i;;raw_rename S c)=Some(point(S k)(shift v)(S i))).
   rewrite H;apply(point_lift k v(S i)).
 - rewrite nat_roundtrip;cbn[bind];apply H.
 - rewrite(IHM1 n0 k v sigma H);cbn[bind].
   rewrite(IHM2(S n0)(S k)(shift v)(lift_replacement sigma));[reflexivity|].
   intros[|i];[reflexivity|].
   change((c<-sigma i;;raw_rename S c)=Some(point(S k)(shift v)(S i))).
   rewrite H;apply(point_lift k v(S i)).
 - rewrite(IHM1 n0 k v sigma H);cbn[bind];rewrite(IHM2 n0 k v sigma H);reflexivity.
Qed.
Theorem substituted_code_exact k n(u:Term nat n)(M:Term nat(S(k+n))) :
 substituted_code k(current k u)M=encode_term(@subst_at nat k n M u).
Proof.
 pose proof(substituted_code_raw M (k+n) k(current k u)
   (fun i=>Some(point k(current k u)i))(fun _=>eq_refl))as H.
 assert(E:raw_replace(fun i=>Some(point k(current k u)i))(encode_term M)=
   Some(encode_term(@subst_at nat k n M u))).
 { unfold subst_at;apply raw_replace_encode;intro i;unfold point.
   destruct(fin_number i=?k)eqn:Ei.
   - apply Nat.eqb_eq in Ei;rewrite(ResourceSubstitutionTransform.ResourceSubstitutionTransform.push_selected k n u i Ei);reflexivity.
   - apply Nat.eqb_neq in Ei.
     destruct(ResourceSubstitutionTransform.ResourceSubstitutionTransform.push_other k n u i Ei)as[j[Hj Hnum]].
     rewrite Hj;cbn[encode_term];rewrite Hnum;reflexivity. }
 rewrite E in H;now injection H as <-.
Qed.

Definition At {n}(k v M M':Term nat n) :=
 NamedBeta.NamedBeta.apply_spine(lift_closed substitution)[k;v;M;M'].
Definition UnaryTerm {n} t(x:Term nat n) := PairTerm(lift_closed(atom t))x.
Definition BinaryTerm {n} t(x y:Term nat n) := UnaryTerm t(PairTerm x y).
Lemma quote_unary tag x : quote(Pair(Atom tag)x)=UnaryTerm tag(quote x).
Proof. unfold UnaryTerm;cbn[quote];rewrite lift_closed_zero;reflexivity. Qed.
Lemma quote_binary tag x y : quote(Pair(Atom tag)(Pair x y))=BinaryTerm tag(quote x)(quote y).
Proof. unfold BinaryTerm,UnaryTerm;cbn[quote];rewrite lift_closed_zero;reflexivity. Qed.

Lemma quote_pi x y : quote(pi_code x y)=BinaryTerm TPi(quote x)(quote y).
Proof. unfold pi_code;apply quote_binary. Qed.
Lemma quote_lam x y : quote(lam_code x y)=BinaryTerm TLam(quote x)(quote y).
Proof. unfold lam_code;apply quote_binary. Qed.
Lemma quote_app x y : quote(app_code x y)=BinaryTerm TApp(quote x)(quote y).
Proof. unfold app_code;apply quote_binary. Qed.
Definition sort_application {n}(k v r h:Term nat n) :=
 NamedBeta.NamedBeta.apply_spine(lift_closed sort)[k;v;r;h].
Definition selected_application {n}(k v hk hv:Term nat n) :=
 NamedBeta.NamedBeta.apply_spine(lift_closed selected)[k;v;hk;hv].
Definition other_application {n}(k v i j h:Term nat n) :=
 NamedBeta.NamedBeta.apply_spine(lift_closed other)[k;v;i;j;h].
Definition binder_application {n} b(k kp v vp A Ap B Bp hk hv hA hB:Term nat n) :=
 NamedBeta.NamedBeta.apply_spine(lift_closed(binder b))[k;kp;v;vp;A;Ap;B;Bp;hk;hv;hA;hB].
Definition app_application {n}(k v f fp x xp hf hx:Term nat n) :=
 NamedBeta.NamedBeta.apply_spine(lift_closed application)[k;v;f;fp;x;xp;hf;hx].

Theorem sort_application_typed k v r h :
 Typed ε k carrier -> Typed ε v carrier -> Typed ε r carrier ->
 Typed ε h(NumTerm r) ->
 Typed ε(sort_application k v r h)(At k v(UnaryTerm TSort r)(UnaryTerm TSort r)).
Proof.
 intros Hk Hv Hr Hh;unfold sort_application;rewrite lift_closed_zero.
 eapply NamedBeta.NamedBeta.named_spine_application with(fields:=sort_args)(e:=fun _=>None)
  (F:=sort_type)(body:=Subst(NVar 10)(NVar 11)(Unary TSort(NVar 12))(Unary TSort(NVar 12))).
 - unfold sort_args;repeat(eapply NamedBeta.NamedBeta.named_spine_cons;
   [reflexivity|first[exact Hk|exact Hv|exact Hr|exact Hh]|]);constructor.
 - apply NamedTemplates.NamedTemplates.close_evaluate.
 - cbn[NamedTemplates.NamedTemplates.evaluate NamedTemplates.NamedTemplates.update napps Subst Unary Node fold_left map];
   unfold At,UnaryTerm,PairTerm;rewrite !lift_closed_zero;unfold NamedBeta.NamedBeta.apply_spine;cbn[fold_left];reflexivity.
 - exact sort_typed.
Qed.
Theorem selected_application_typed k v hk hv :
 Typed ε k carrier -> Typed ε v carrier -> Typed ε hk(NumTerm k) -> Typed ε hv(app gen v) ->
 Typed ε(selected_application k v hk hv)(At k v(UnaryTerm TVar k)v).
Proof.
 intros Hk Hv Hhk Hhv;unfold selected_application;rewrite lift_closed_zero.
 eapply NamedBeta.NamedBeta.named_spine_application with(fields:=selected_args)(e:=fun _=>None)
  (F:=selected_type)(body:=Subst(NVar 10)(NVar 11)(Unary TVar(NVar 10))(NVar 11)).
 - unfold selected_args;repeat(eapply NamedBeta.NamedBeta.named_spine_cons;
   [reflexivity|first[exact Hk|exact Hv|exact Hhk|exact Hhv]|]);constructor.
 - apply NamedTemplates.NamedTemplates.close_evaluate.
 - cbn[NamedTemplates.NamedTemplates.evaluate NamedTemplates.NamedTemplates.update napps Subst Unary Node fold_left map];
   unfold At,UnaryTerm,PairTerm;rewrite !lift_closed_zero;unfold NamedBeta.NamedBeta.apply_spine;cbn[fold_left];reflexivity.
 - exact selected_typed.
Qed.
Theorem other_application_typed k v i j h :
 Typed ε k carrier -> Typed ε v carrier -> Typed ε i carrier -> Typed ε j carrier ->
 Typed ε h(ResourceSourceLiftIndexRealization.ResourceSourceLiftIndexRealization.At k j i) ->
 Typed ε(other_application k v i j h)(At k v(UnaryTerm TVar i)(UnaryTerm TVar j)).
Proof.
 intros Hk Hv Hi Hj Hh;unfold other_application;rewrite lift_closed_zero.
 eapply NamedBeta.NamedBeta.named_spine_application with(fields:=other_args)(e:=fun _=>None)
  (F:=other_type)(body:=Subst(NVar 10)(NVar 11)(Unary TVar(NVar 12))(Unary TVar(NVar 13))).
 - unfold other_args;repeat(eapply NamedBeta.NamedBeta.named_spine_cons;
   [reflexivity|first[exact Hk|exact Hv|exact Hi|exact Hj|exact Hh]|]);constructor.
 - apply NamedTemplates.NamedTemplates.close_evaluate.
 - cbn[NamedTemplates.NamedTemplates.evaluate NamedTemplates.NamedTemplates.update napps Subst Unary Node fold_left map];
   unfold At,UnaryTerm,PairTerm;rewrite !lift_closed_zero;unfold NamedBeta.NamedBeta.apply_spine;cbn[fold_left];reflexivity.
 - exact other_typed.
Qed.
Theorem binder_application_typed b k kp v vp A Ap B Bp hk hv hA hB :
 Typed ε k carrier -> Typed ε kp carrier -> Typed ε v carrier -> Typed ε vp carrier ->
 Typed ε A carrier -> Typed ε Ap carrier -> Typed ε B carrier -> Typed ε Bp carrier ->
 Typed ε hk(SuccTerm k kp) ->
 Typed ε hv(ResourceSourceLiftRealization.ResourceSourceLiftRealization.At(atom NZero)v vp) ->
 Typed ε hA(At k v A Ap) -> Typed ε hB(At kp vp B Bp) ->
 Typed ε(binder_application b k kp v vp A Ap B Bp hk hv hA hB)
  (At k v(BinaryTerm(if b then TPi else TLam)A B)(BinaryTerm(if b then TPi else TLam)Ap Bp)).
Proof.
 intros Hk Hkp Hv Hvp HA HAp HB HBp Hhk Hhv HhA HhB.
 unfold binder_application;rewrite lift_closed_zero.
 eapply NamedBeta.NamedBeta.named_spine_application with(fields:=binder_args)(e:=fun _=>None)
  (F:=binder_type b)(body:=Subst(NVar 10)(NVar 12)
   (Binary(if b then TPi else TLam)(NVar 14)(NVar 16))
   (Binary(if b then TPi else TLam)(NVar 15)(NVar 17))).
 - unfold binder_args,binder_codes,binder_edge;repeat(eapply NamedBeta.NamedBeta.named_spine_cons;
   [reflexivity|first[exact Hk|exact Hkp|exact Hv|exact Hvp|exact HA|exact HAp|exact HB|exact HBp|exact Hhk|exact Hhv|exact HhA|exact HhB]|]);constructor.
 - destruct b;apply NamedTemplates.NamedTemplates.close_evaluate.
 - destruct b;cbn[NamedTemplates.NamedTemplates.evaluate NamedTemplates.NamedTemplates.update napps Subst Unary Binary Node fold_left map];
   unfold At,UnaryTerm,BinaryTerm,PairTerm;rewrite !lift_closed_zero;unfold NamedBeta.NamedBeta.apply_spine;cbn[fold_left];reflexivity.
 - exact(binder_typed b).
Qed.
Theorem app_application_typed k v f fp x xp hf hx :
 Typed ε k carrier -> Typed ε v carrier -> Typed ε f carrier -> Typed ε fp carrier ->
 Typed ε x carrier -> Typed ε xp carrier ->
 Typed ε hf(At k v f fp) -> Typed ε hx(At k v x xp) ->
 Typed ε(app_application k v f fp x xp hf hx)
  (At k v(BinaryTerm TApp f x)(BinaryTerm TApp fp xp)).
Proof.
 intros Hk Hv Hf Hfp Hx Hxp Hhf Hhx;unfold app_application;rewrite lift_closed_zero.
 eapply NamedBeta.NamedBeta.named_spine_application with(fields:=app_args)(e:=fun _=>None)
  (F:=app_type)(body:=Subst(NVar 10)(NVar 11)(Binary TApp(NVar 12)(NVar 14))(Binary TApp(NVar 13)(NVar 15))).
 - unfold app_args,app_codes;repeat(eapply NamedBeta.NamedBeta.named_spine_cons;
   [reflexivity|first[exact Hk|exact Hv|exact Hf|exact Hfp|exact Hx|exact Hxp|exact Hhf|exact Hhx]|]);constructor.
 - apply NamedTemplates.NamedTemplates.close_evaluate.
 - cbn[NamedTemplates.NamedTemplates.evaluate NamedTemplates.NamedTemplates.update napps Subst Unary Binary Node fold_left map];
   unfold At,UnaryTerm,BinaryTerm,PairTerm;rewrite !lift_closed_zero;unfold NamedBeta.NamedBeta.apply_spine;cbn[fold_left];reflexivity.
 - exact application_typed.
Qed.

Fixpoint witness {m n} k(v:Term nat n)(M:Term nat m):closed_term :=
 match M with
 |𝓤 r=>sort_application(quote(encode_nat k))(quote(encode_term v))(quote(encode_nat r))(natural_witness r)
 |var i=>if Nat.eqb(fin_number i)k then
   selected_application(quote(encode_nat k))(quote(encode_term v))(natural_witness k)(generation4(encode_term v))
   else other_application(quote(encode_nat k))(quote(encode_term v))(quote(encode_nat(fin_number i)))
    (quote(encode_nat(lower k(fin_number i))))
    (ResourceSubstitutionNativeUnselectedRealization.ResourceSubstitutionNativeUnselectedRealization.inverse_index_witness k(fin_number i))
 |Π A B=>binder_application true(quote(encode_nat k))(quote(encode_nat(S k)))
   (quote(encode_term v))(quote(encode_term(shift v)))
   (quote(encode_term A))(quote(substituted_code k v A))
   (quote(encode_term B))(quote(substituted_code(S k)(shift v)B))
   (natural_successor_witness k)(ResourceSourceLiftRealization.ResourceSourceLiftRealization.witness 0 v)
   (witness k v A)(witness(S k)(shift v)B)
 |lam A B=>binder_application false(quote(encode_nat k))(quote(encode_nat(S k)))
   (quote(encode_term v))(quote(encode_term(shift v)))
   (quote(encode_term A))(quote(substituted_code k v A))
   (quote(encode_term B))(quote(substituted_code(S k)(shift v)B))
   (natural_successor_witness k)(ResourceSourceLiftRealization.ResourceSourceLiftRealization.witness 0 v)
   (witness k v A)(witness(S k)(shift v)B)
 |app f x=>app_application(quote(encode_nat k))(quote(encode_term v))
   (quote(encode_term f))(quote(substituted_code k v f))(quote(encode_term x))(quote(substituted_code k v x))
   (witness k v f)(witness k v x)
 end.
Lemma zero_lift_typed {n}(v:Term nat n) :
 Typed ε(ResourceSourceLiftRealization.ResourceSourceLiftRealization.witness 0 v)
 (ResourceSourceLiftRealization.ResourceSourceLiftRealization.At(atom NZero)
  (quote(encode_term v))(quote(encode_term(shift v)))).
Proof.
 pose proof(ResourceSourceLiftRealization.ResourceSourceLiftRealization.standard_typed 0 n v)as H.
 rewrite ResourceAnalysisShift.ResourceAnalysisShift.shift_term_zero in H;exact H.
Qed.
Theorem witness_typed {m}(M:Term nat m) : forall n k(v:Term nat n),
 Typed ε(witness k v M)
  (At(quote(encode_nat k))(quote(encode_term v))(quote(encode_term M))(quote(substituted_code k v M))).
Proof.
 induction M;intros n0 k v;cbn[witness substituted_code encode_term point].
 - apply sort_application_typed;auto using quote_typed,natural_witness_typed.
 - apply(binder_application_typed true);auto using quote_typed,natural_successor_witness_typed,zero_lift_typed.
 - destruct(fin_number f=?k)eqn:E;unfold point;rewrite E.
   + apply Nat.eqb_eq in E;rewrite E;apply selected_application_typed;auto using quote_typed,natural_witness_typed,generation4_typed.
   + apply other_application_typed;auto using quote_typed.
     apply ResourceSubstitutionNativeUnselectedRealization.ResourceSubstitutionNativeUnselectedRealization.inverse_index_witness_typed.
     now apply Nat.eqb_neq.
 - apply(binder_application_typed false);auto using quote_typed,natural_successor_witness_typed,zero_lift_typed.
 - apply app_application_typed;auto using quote_typed.
Qed.
Theorem standard_typed k n(u:Term nat n)(M:Term nat(S(k+n))) :
 Typed ε(witness k(current k u)M)
 (At(quote(encode_nat k))(quote(encode_term(current k u)))(quote(encode_term M))
  (quote(encode_term(@subst_at nat k n M u)))).
Proof. rewrite <-substituted_code_exact;apply witness_typed. Qed.

Definition project {n}(k v M M' h:Term nat n) :=
 NamedBeta.NamedBeta.apply_spine(lift_closed ResourceSourceSubstitutionConsumers.ResourceSourceSubstitutionConsumers.extract)[k;v;M;M';h].
Definition generate {n} output(k v M M' h:Term nat n) :=
 NamedBeta.NamedBeta.apply_spine(lift_closed(ResourceSourceSubstitutionConsumers.ResourceSourceSubstitutionConsumers.generation output))[k;v;M;M';h].
Theorem project_application k v M M' h :
 Typed ε k carrier -> Typed ε v carrier -> Typed ε M carrier -> Typed ε M' carrier ->
 Typed ε h(At k v M M') -> Typed ε(project k v M M' h)carrier.
Proof.
 intros Hk Hv HM HM' Hh;unfold project;rewrite lift_closed_zero.
 eapply NamedBeta.NamedBeta.named_spine_application with
  (fields:=ResourceSourceSubstitutionConsumers.ResourceSourceSubstitutionConsumers.endpoints)(e:=fun _=>None)
  (F:=ResourceSourceSubstitutionConsumers.ResourceSourceSubstitutionConsumers.extract_type)(body:=C).
 - unfold ResourceSourceSubstitutionConsumers.ResourceSourceSubstitutionConsumers.endpoints,indices;
   repeat(eapply NamedBeta.NamedBeta.named_spine_cons;
    [reflexivity|first[exact Hk|exact Hv|exact HM|exact HM'|exact Hh]|]);constructor.
 - apply NamedTemplates.NamedTemplates.close_evaluate.
 - reflexivity.
 - exact ResourceSourceSubstitutionConsumers.ResourceSourceSubstitutionConsumers.extract_typed.
Qed.
Theorem generation_application output k v M M' h :
 Typed ε k carrier -> Typed ε v carrier -> Typed ε M carrier -> Typed ε M' carrier ->
 Typed ε h(At k v M M') ->
 Typed ε(generate output k v M M' h)(app gen(if output then M' else M)).
Proof.
 intros Hk Hv HM HM' Hh;unfold generate;rewrite lift_closed_zero.
 eapply NamedBeta.NamedBeta.named_spine_application with
  (fields:=ResourceSourceSubstitutionConsumers.ResourceSourceSubstitutionConsumers.endpoints)(e:=fun _=>None)
  (F:=ResourceSourceSubstitutionConsumers.ResourceSourceSubstitutionConsumers.generation_type output)
  (body:=G(if output then NVar 3 else NVar 2)).
 - unfold ResourceSourceSubstitutionConsumers.ResourceSourceSubstitutionConsumers.endpoints,indices;
   repeat(eapply NamedBeta.NamedBeta.named_spine_cons;
    [reflexivity|first[exact Hk|exact Hv|exact HM|exact HM'|exact Hh]|]);constructor.
 - destruct output;apply NamedTemplates.NamedTemplates.close_evaluate.
 - destruct output;reflexivity.
 - exact(ResourceSourceSubstitutionConsumers.ResourceSourceSubstitutionConsumers.generation_typed output).
Qed.
Definition z0 : Term nat 12 := var(fzero).
Definition z1 : Term nat 12 := var(fsucc(fzero)).
Definition z2 : Term nat 12 := var(fsucc(fsucc(fzero))).
Definition z3 : Term nat 12 := var(fsucc(fsucc(fsucc(fzero)))).
Definition z4 : Term nat 12 := var(fsucc(fsucc(fsucc(fsucc(fzero))))).
Definition z5 : Term nat 12 := var(fsucc(fsucc(fsucc(fsucc(fsucc(fzero)))))).
Definition z6 : Term nat 12 := var(fsucc(fsucc(fsucc(fsucc(fsucc(fsucc(fzero))))))).
Definition z7 : Term nat 12 := var(fsucc(fsucc(fsucc(fsucc(fsucc(fsucc(fsucc(fzero)))))))).
Definition z8 : Term nat 12 := var(fsucc(fsucc(fsucc(fsucc(fsucc(fsucc(fsucc(fsucc(fzero))))))))).
Definition z9 : Term nat 12 := var(fsucc(fsucc(fsucc(fsucc(fsucc(fsucc(fsucc(fsucc(fsucc(fzero)))))))))).
Definition z10 : Term nat 12 := var(fsucc(fsucc(fsucc(fsucc(fsucc(fsucc(fsucc(fsucc(fsucc(fsucc(fzero))))))))))).
Definition z11 : Term nat 12 := var(fsucc(fsucc(fsucc(fsucc(fsucc(fsucc(fsucc(fsucc(fsucc(fsucc(fsucc(fzero)))))))))))).

Lemma sort_schema :
 project z0 z1(UnaryTerm TSort z2)(UnaryTerm TSort z2)(sort_application z0 z1 z2 z3) =ᵝ  UnaryTerm TSort z2.
Proof. apply(RkEval.convert_equal_sound 4096);vm_compute;reflexivity. Qed.
Theorem sort_constructor_beta {n}(k v r h:Term nat n) :
 project k v(UnaryTerm TSort r)(UnaryTerm TSort r)(sort_application k v r h) =ᵝ  UnaryTerm TSort r.
Proof.
 pose proof(replace_equiv(fin_match k(fin_match v(fin_match r(fin_match h(fin_match k(fin_match k(fin_match k(fin_match k(fin_match k(fin_match k(fin_match k(fin_match k(fun i:Fin 0=>match i with end))))))))))))) _ _(sort_schema))as H.
unfold project,sort_application,UnaryTerm,BinaryTerm,PairTerm,z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11 in *;
 cbn[NamedBeta.NamedBeta.apply_spine]in *;structural_substitution_in H;exact H.
Qed.

Lemma selected_schema :
 project z0 z1(UnaryTerm TVar z0)z1(selected_application z0 z1 z2 z3) =ᵝ  z1.
Proof. apply(RkEval.convert_equal_sound 4096);vm_compute;reflexivity. Qed.
Theorem selected_constructor_beta {n}(k v hk hv:Term nat n) :
 project k v(UnaryTerm TVar k)v(selected_application k v hk hv) =ᵝ  v.
Proof.
 pose proof(replace_equiv(fin_match k(fin_match v(fin_match hk(fin_match hv(fin_match k(fin_match k(fin_match k(fin_match k(fin_match k(fin_match k(fin_match k(fin_match k(fun i:Fin 0=>match i with end))))))))))))) _ _(selected_schema))as H.
unfold project,selected_application,UnaryTerm,BinaryTerm,PairTerm,z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11 in *;
 cbn[NamedBeta.NamedBeta.apply_spine]in *;structural_substitution_in H;exact H.
Qed.

Lemma other_schema :
 project z0 z1(UnaryTerm TVar z2)(UnaryTerm TVar z3)(other_application z0 z1 z2 z3 z4) =ᵝ  UnaryTerm TVar z3.
Proof. apply(RkEval.convert_equal_sound 4096);vm_compute;reflexivity. Qed.
Theorem other_constructor_beta {n}(k v i j h:Term nat n) :
 project k v(UnaryTerm TVar i)(UnaryTerm TVar j)(other_application k v i j h) =ᵝ  UnaryTerm TVar j.
Proof.
 pose proof(replace_equiv(fin_match k(fin_match v(fin_match i(fin_match j(fin_match h(fin_match k(fin_match k(fin_match k(fin_match k(fin_match k(fin_match k(fin_match k(fun i:Fin 0=>match i with end))))))))))))) _ _(other_schema))as H.
unfold project,other_application,UnaryTerm,BinaryTerm,PairTerm,z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11 in *;
 cbn[NamedBeta.NamedBeta.apply_spine]in *;structural_substitution_in H;exact H.
Qed.

(** Contract only fixed named lambda spines. All closed annotations remain
    symbolic throughout; this proves original beta without a normalizer fuel. *)
Inductive HeadArguments {n} : list(nat*named) -> NamedTemplates.NamedTemplates.environment n ->
 list(Term nat n) -> NamedTemplates.NamedTemplates.environment n -> Prop :=
| head_nil e : HeadArguments [] e [] e
| head_cons x A fields e arg args final :
 HeadArguments fields(NamedTemplates.NamedTemplates.update e x arg)args final ->
 HeadArguments((x,A)::fields)e(arg::args)final.
Lemma spine_congruence {n}(f g:Term nat n)xs : f =ᵝ g ->
 NamedBeta.NamedBeta.apply_spine f xs =ᵝ NamedBeta.NamedBeta.apply_spine g xs.
Proof. revert f g;induction xs;intros f g H;cbn[NamedBeta.NamedBeta.apply_spine];
 [exact H|apply IHxs,beta_app;[exact H|reflexivity]]. Qed.
Lemma head_spine_beta {n} fields e args final : @HeadArguments n fields e args final ->
 forall body f result,
 NamedTemplates.NamedTemplates.evaluate(nlams fields body)e=Some f ->
 NamedTemplates.NamedTemplates.evaluate body final=Some result ->
 NamedBeta.NamedBeta.apply_spine f args =ᵝ result.
Proof.
 intro H;induction H as[e|x A fs e arg args final H IH];intros body f result Hf Hr.
 - cbn[nlams fold_right]in Hf;rewrite Hf in Hr;injection Hr as <-;reflexivity.
 - cbn[nlams fold_right]in Hf.
   destruct(NamedBeta.NamedBeta.named_application_result e x A(nlams fs body)f arg Hf)as[g[Hg Bg]].
   cbn[NamedBeta.NamedBeta.apply_spine].
   eapply beta_trans;[apply spine_congruence;exact Bg|].
   exact(IH body g result Hg Hr).
Qed.
Definition assignments {n}(xs:list(nat*Term nat n)) :=
 fold_left(fun e xa=>NamedTemplates.NamedTemplates.update e(fst xa)(snd xa))xs(fun _=>None).
Definition output_motive := close(nlams indices ResourceSourceSubstitutionConsumers.ResourceSourceSubstitutionConsumers.padded_data)eq_refl.
Definition output_sort := close ResourceSourceSubstitutionConsumers.ResourceSourceSubstitutionConsumers.extract_sort eq_refl.
Definition output_selected := close ResourceSourceSubstitutionConsumers.ResourceSourceSubstitutionConsumers.extract_selected eq_refl.
Definition output_other := close ResourceSourceSubstitutionConsumers.ResourceSourceSubstitutionConsumers.extract_other eq_refl.
Definition output_binder tag := close(ResourceSourceSubstitutionConsumers.ResourceSourceSubstitutionConsumers.extract_binder tag)eq_refl.
Definition output_app := close ResourceSourceSubstitutionConsumers.ResourceSourceSubstitutionConsumers.extract_app eq_refl.
Definition algebra := [output_motive;output_sort;output_selected;output_other;output_binder TPi;output_binder TLam;output_app].
Definition algebra_named :=
 [nlams indices ResourceSourceSubstitutionConsumers.ResourceSourceSubstitutionConsumers.padded_data;
 ResourceSourceSubstitutionConsumers.ResourceSourceSubstitutionConsumers.extract_sort;
 ResourceSourceSubstitutionConsumers.ResourceSourceSubstitutionConsumers.extract_selected;
 ResourceSourceSubstitutionConsumers.ResourceSourceSubstitutionConsumers.extract_other;
 ResourceSourceSubstitutionConsumers.ResourceSourceSubstitutionConsumers.extract_binder TPi;
 ResourceSourceSubstitutionConsumers.ResourceSourceSubstitutionConsumers.extract_binder TLam;
 ResourceSourceSubstitutionConsumers.ResourceSourceSubstitutionConsumers.extract_app].
Lemma algebra_evaluate n(e:NamedTemplates.NamedTemplates.environment n) :
 Forall2(fun a t=>NamedTemplates.NamedTemplates.evaluate a e=Some t)
 algebra_named(map lift_closed algebra).
Proof.
 unfold algebra_named,algebra;cbn[map];
 repeat(apply Forall2_cons;[apply NamedTemplates.NamedTemplates.evaluate_close|]);constructor.
Qed.
Definition Fold {n}(h:Term nat n) := NamedBeta.NamedBeta.apply_spine h(map lift_closed algebra).
Lemma project_fold_beta {n}(k v M M' h:Term nat n) :
 project k v M M' h =ᵝ  app(Fold h)(lift_closed(atom NZero)).
Proof.
 unfold project;eapply head_spine_beta with
 (fields:=ResourceSourceSubstitutionConsumers.ResourceSourceSubstitutionConsumers.endpoints)
 (e:=fun _=>None)(final:=assignments[(0,k);(1,v);(2,M);(3,M');(4,h)])
 (body:=NApp(napps(NVar 4)[nlams indices ResourceSourceSubstitutionConsumers.ResourceSourceSubstitutionConsumers.padded_data;
 ResourceSourceSubstitutionConsumers.ResourceSourceSubstitutionConsumers.extract_sort;
 ResourceSourceSubstitutionConsumers.ResourceSourceSubstitutionConsumers.extract_selected;
 ResourceSourceSubstitutionConsumers.ResourceSourceSubstitutionConsumers.extract_other;
 ResourceSourceSubstitutionConsumers.ResourceSourceSubstitutionConsumers.extract_binder TPi;
 ResourceSourceSubstitutionConsumers.ResourceSourceSubstitutionConsumers.extract_binder TLam;
 ResourceSourceSubstitutionConsumers.ResourceSourceSubstitutionConsumers.extract_app])
 ResourceSourceSubstitutionConsumers.ResourceSourceSubstitutionConsumers.dummy).
 - unfold ResourceSourceSubstitutionConsumers.ResourceSourceSubstitutionConsumers.endpoints,indices,assignments;
   cbn[fold_left fst snd];repeat apply head_cons;apply head_nil.
 - apply NamedTemplates.NamedTemplates.evaluate_close.
 - change(match NamedTemplates.NamedTemplates.evaluate(napps(NVar 4)algebra_named)
    (assignments[(0,k);(1,v);(2,M);(3,M');(4,h)]) with
    |Some f=>Some(app f(lift_closed(atom NZero)))|None=>None end=
    Some(app(Fold h)(lift_closed(atom NZero)))).
   assert(E:NamedTemplates.NamedTemplates.evaluate(napps(NVar 4)algebra_named)
    (assignments[(0,k);(1,v);(2,M);(3,M');(4,h)])=Some(Fold h)).
   { unfold Fold;eapply NamedAbstraction.NamedAbstraction.evaluate_napps;
      [apply algebra_evaluate|reflexivity]. }
   rewrite E;reflexivity.
Qed.
Lemma binder_fold_beta {n} (b:bool)(k kp v vp A Ap B Bp hk hv hA hB:Term nat n) :
 Fold(binder_application b k kp v vp A Ap B Bp hk hv hA hB) =ᵝ  NamedBeta.NamedBeta.apply_spine(lift_closed(output_binder(if b then TPi else TLam)))[k;kp;v;vp;A;Ap;B;Bp;hk;hv;Fold hA;Fold hB].
Proof.
 unfold Fold,binder_application;rewrite <-NamedBeta.NamedBeta.apply_spine_append.
 eapply head_spine_beta with(fields:=binder_args++fields)(e:=fun _=>None)
 (final:=assignments[(10,k);(11,kp);(12,v);(13,vp);(14,A);(15,Ap);(16,B);(17,Bp);(18,hk);(19,hv);(20,hA);(21,hB);(800,lift_closed output_motive);(801,lift_closed output_sort);(802,lift_closed output_selected);(803,lift_closed output_other);(804,lift_closed (output_binder TPi));(805,lift_closed (output_binder TLam));(806,lift_closed output_app)])(body:=napps(NVar(if b then 804 else 805))[NVar 10;NVar 11;NVar 12;NVar 13;NVar 14;NVar 15;NVar 16;NVar 17;NVar 18;NVar 19;use_subst(NVar 20);use_subst(NVar 21)]).
 - unfold binder_args,binder_codes,binder_edge,fields,algebra,assignments;
   cbn[map List.app fold_left fst snd];repeat apply head_cons;apply head_nil.
 - destruct b;apply NamedTemplates.NamedTemplates.evaluate_close.
 - destruct b;cbn[napps fold_left map use_subst NamedTemplates.NamedTemplates.evaluate
     NamedTemplates.NamedTemplates.update assignments fst snd];
   unfold Fold,algebra,NamedBeta.NamedBeta.apply_spine;reflexivity.
Qed.
Lemma binder_method_beta {n} (b:bool)(k kp v vp A Ap B Bp hk hv hA hB:Term nat n) :
 NamedBeta.NamedBeta.apply_spine(lift_closed(output_binder(if b then TPi else TLam)))
  [k;kp;v;vp;A;Ap;B;Bp;hk;hv;hA;hB;lift_closed(atom NZero)] =ᵝ 
 BinaryTerm (if b then TPi else TLam)(app hA(lift_closed(atom NZero)))(app hB(lift_closed(atom NZero))).
Proof.
 eapply head_spine_beta with(fields:=binder_codes++binder_edge++[(20,ResourceSourceSubstitutionConsumers.ResourceSourceSubstitutionConsumers.padded_data);(21,ResourceSourceSubstitutionConsumers.ResourceSourceSubstitutionConsumers.padded_data);(900,C)])(e:=fun _=>None)
 (final:=assignments[(10,k);(11,kp);(12,v);(13,vp);(14,A);(15,Ap);(16,B);(17,Bp);(18,hk);(19,hv);(20,hA);(21,hB);(900,lift_closed(atom NZero))])(body:=Binary (if b then TPi else TLam)(NApp(NVar 20)(NVar 900))(NApp(NVar 21)(NVar 900))).
 - unfold binder_codes,binder_edge,assignments;
   cbn[List.app fold_left fst snd];repeat apply head_cons;apply head_nil.
 - destruct b;apply NamedTemplates.NamedTemplates.evaluate_close.
 - destruct b;cbn[napps fold_left map Binary Unary Node NamedTemplates.NamedTemplates.evaluate
   NamedTemplates.NamedTemplates.update assignments fst snd];
   unfold BinaryTerm,UnaryTerm,PairTerm;reflexivity.
Qed.
Lemma app_fold_beta {n}(k v f fp x xp hf hx:Term nat n) :
 Fold(app_application k v f fp x xp hf hx) =ᵝ  NamedBeta.NamedBeta.apply_spine(lift_closed(output_app))[k;v;f;fp;x;xp;Fold hf;Fold hx].
Proof.
 unfold Fold,app_application;rewrite <-NamedBeta.NamedBeta.apply_spine_append.
 eapply head_spine_beta with(fields:=app_args++fields)(e:=fun _=>None)
 (final:=assignments[(10,k);(11,v);(12,f);(13,fp);(14,x);(15,xp);(16,hf);(17,hx);(800,lift_closed output_motive);(801,lift_closed output_sort);(802,lift_closed output_selected);(803,lift_closed output_other);(804,lift_closed (output_binder TPi));(805,lift_closed (output_binder TLam));(806,lift_closed output_app)])(body:=napps(NVar 806)[NVar 10;NVar 11;NVar 12;NVar 13;NVar 14;NVar 15;use_subst(NVar 16);use_subst(NVar 17)]).
 - unfold app_args,app_codes,fields,algebra,assignments;
   cbn[map List.app fold_left fst snd];repeat apply head_cons;apply head_nil.
 - apply NamedTemplates.NamedTemplates.evaluate_close.
 - cbn[napps fold_left map use_subst NamedTemplates.NamedTemplates.evaluate
     NamedTemplates.NamedTemplates.update assignments fst snd];
   unfold Fold,algebra,NamedBeta.NamedBeta.apply_spine;reflexivity.
Qed.
Lemma app_method_beta {n}(k v f fp x xp hf hx:Term nat n) :
 NamedBeta.NamedBeta.apply_spine(lift_closed(output_app))
  [k;v;f;fp;x;xp;hf;hx;lift_closed(atom NZero)] =ᵝ 
 BinaryTerm TApp(app hf(lift_closed(atom NZero)))(app hx(lift_closed(atom NZero))).
Proof.
 eapply head_spine_beta with(fields:=app_codes++[(16,ResourceSourceSubstitutionConsumers.ResourceSourceSubstitutionConsumers.padded_data);(17,ResourceSourceSubstitutionConsumers.ResourceSourceSubstitutionConsumers.padded_data);(900,C)])(e:=fun _=>None)
 (final:=assignments[(10,k);(11,v);(12,f);(13,fp);(14,x);(15,xp);(16,hf);(17,hx);(900,lift_closed(atom NZero))])(body:=Binary TApp(NApp(NVar 16)(NVar 900))(NApp(NVar 17)(NVar 900))).
 - unfold app_codes,assignments;
   cbn[List.app fold_left fst snd];repeat apply head_cons;apply head_nil.
 - apply NamedTemplates.NamedTemplates.evaluate_close.
 - cbn[napps fold_left map Binary Unary Node NamedTemplates.NamedTemplates.evaluate
   NamedTemplates.NamedTemplates.update assignments fst snd];
   unfold BinaryTerm,UnaryTerm,PairTerm;reflexivity.
Qed.
Lemma binary_congruence {n} tag(x x' y y':Term nat n) :
 x  =ᵝ  x' -> y  =ᵝ  y' -> BinaryTerm tag x y =ᵝ  BinaryTerm tag x' y'.
Proof.
 intros Hx Hy;unfold BinaryTerm,UnaryTerm,PairTerm.
 apply beta_app;[apply beta_app;reflexivity|].
 apply beta_app;[apply beta_app;[reflexivity|exact Hx]|exact Hy].
Qed.
Theorem binder_constructor_beta {n}(b:bool)(k kp v vp A Ap B Bp hk hv hA hB:Term nat n) :
 project k v(BinaryTerm(if b then TPi else TLam)A B)(BinaryTerm(if b then TPi else TLam)Ap Bp)
 (binder_application b k kp v vp A Ap B Bp hk hv hA hB) =ᵝ 
 BinaryTerm(if b then TPi else TLam)(project k v A Ap hA)(project kp vp B Bp hB).
Proof.
 eapply beta_trans;[apply project_fold_beta|].
 eapply beta_trans;[eapply beta_app;[apply binder_fold_beta|reflexivity]|].
 eapply beta_trans;[|apply binary_congruence; symmetry;apply project_fold_beta].
 change(NamedBeta.NamedBeta.apply_spine(lift_closed(output_binder(if b then TPi else TLam)))
 [k;kp;v;vp;A;Ap;B;Bp;hk;hv;Fold hA;Fold hB;lift_closed(atom NZero)] =ᵝ
 BinaryTerm(if b then TPi else TLam)(app(Fold hA)(lift_closed(atom NZero)))(app(Fold hB)(lift_closed(atom NZero)))).
 apply binder_method_beta.
Qed.
Theorem app_constructor_beta {n}(k v f fp x xp hf hx:Term nat n) :
 project k v(BinaryTerm TApp f x)(BinaryTerm TApp fp xp)(app_application k v f fp x xp hf hx) =ᵝ 
 BinaryTerm TApp(project k v f fp hf)(project k v x xp hx).
Proof.
 eapply beta_trans;[apply project_fold_beta|].
 eapply beta_trans;[eapply beta_app;[apply app_fold_beta|reflexivity]|].
 eapply beta_trans;[|apply binary_congruence; symmetry;apply project_fold_beta].
 change(NamedBeta.NamedBeta.apply_spine(lift_closed output_app)
 [k;v;f;fp;x;xp;Fold hf;Fold hx;lift_closed(atom NZero)] =ᵝ
 BinaryTerm TApp(app(Fold hf)(lift_closed(atom NZero)))(app(Fold hx)(lift_closed(atom NZero)))).
 apply app_method_beta.
Qed.
Theorem witness_projection_beta {m}(M:Term nat m) : forall n k(v:Term nat n),
 project(quote(encode_nat k))(quote(encode_term v))(quote(encode_term M))
  (quote(substituted_code k v M))(witness k v M) =ᵝ  quote(substituted_code k v M).
Proof.
 induction M;intros n0 k v;
 cbn[witness substituted_code encode_term point sort_code var_code pi_code lam_code app_code];
 rewrite ?quote_binary,?quote_unary.
 - apply sort_constructor_beta.
 - eapply beta_trans;[apply(binder_constructor_beta true)|].
   rewrite quote_pi;apply binary_congruence;[apply IHM1|apply IHM2].
 - destruct(fin_number f=?k)eqn:E;unfold point;rewrite E;cbn[var_code];rewrite ?quote_unary.
   + apply Nat.eqb_eq in E;rewrite E;apply selected_constructor_beta.
   + apply other_constructor_beta.
 - eapply beta_trans;[apply(binder_constructor_beta false)|].
   rewrite quote_lam;apply binary_congruence;[apply IHM1|apply IHM2].
 - eapply beta_trans;[apply app_constructor_beta|].
   rewrite quote_app;apply binary_congruence;[apply IHM1|apply IHM2].
Qed.
Definition standard_generation output k n(u:Term nat n)(M:Term nat(S(k+n))) :=
 generate output(quote(encode_nat k))(quote(encode_term(current k u)))
  (quote(encode_term M))(quote(encode_term(@subst_at nat k n M u)))(witness k(current k u)M).
Definition standard_projection k n(u:Term nat n)(M:Term nat(S(k+n))) :=
 project(quote(encode_nat k))(quote(encode_term(current k u)))
  (quote(encode_term M))(quote(encode_term(@subst_at nat k n M u)))(witness k(current k u)M).
Theorem standard_generation_typed output k n(u:Term nat n)(M:Term nat(S(k+n))) :
 Typed ε(standard_generation output k n u M)
  (app gen(quote(if output then encode_term(@subst_at nat k n M u)else encode_term M))).
Proof.
 unfold standard_generation;destruct output;apply generation_application;
 auto using quote_typed,standard_typed.
Qed.
Theorem standard_projection_typed k n(u:Term nat n)(M:Term nat(S(k+n))) :
 Typed ε(standard_projection k n u M)carrier.
Proof. unfold standard_projection;apply project_application;auto using quote_typed,standard_typed. Qed.
Theorem standard_projection_beta k n(u:Term nat n)(M:Term nat(S(k+n))) :
 standard_projection k n u M =ᵝ  quote(encode_term(@subst_at nat k n M u)).
Proof.
 unfold standard_projection;rewrite <-substituted_code_exact;apply witness_projection_beta.
Qed.
End ResourceSourceSubstitutionRealization.
Print Assumptions ResourceSourceSubstitutionRealization.standard_typed.
Print Assumptions ResourceSourceSubstitutionRealization.witness_projection_beta.
Print Assumptions ResourceSourceSubstitutionRealization.standard_generation_typed.
Print Assumptions ResourceSourceSubstitutionRealization.standard_projection_typed.
Print Assumptions ResourceSourceSubstitutionRealization.standard_projection_beta.

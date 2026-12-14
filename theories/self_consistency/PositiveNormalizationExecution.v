(** Total, stage-indexed instrumentation of the existing partial workers.
    Every Some/None outcome is retained. Main-call trees record literal finite
    fields; their measures are not native auxiliary-witness or bit-runtime
    bounds. Sibling calls use declared eager evaluation from left to right.
    Primitive syntax charges are separate from main-call counts. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.SelfConsistency Require Import StructuralCodes
  PositiveNormalizationCertificates PositiveNormalizationSerialization
  PositiveNormalizationStratified PositiveNormalizationSyntaxBounds
  PositiveNormalizationExecutionTrace.
Import ListNotations.

Module PositiveNormalizationExecution.
Import PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationSerialization.PositiveNormalizationSerialization
  PositiveNormalizationStratified.PositiveNormalizationStratified
  PositiveNormalizationSyntaxBounds.PositiveNormalizationSyntaxBounds.

Export PositiveNormalizationExecutionTrace.PositiveNormalizationExecutionTrace.

Definition optional {A} (encode : A -> code) (o : option A) :=
  match o with None => Atom GEmpty | Some x => Pair (Atom GExtend) (encode x) end.
Definition encode_atomic (o : atomic_or_normal) :=
  match o with inl a => Pair (Atom CVar) (encodeA a)
             | inr d => Pair (Atom CConversion) (encodeN d) end.

(** All scope/stage labels and literal worker inputs and output are recorded.
    Extra fields retain an actual witness_target result when consulted. *)
Definition fields stage cutoff scope t d u du out extra :=
  [encode_nat stage;encode_nat cutoff;encode_nat scope;t;d;u;du;out] ++ extra.
Definition AppRun := forall n, NCert -> Term nat n -> Term nat n -> NCert -> run NCert.
Definition SubRun := forall m n, NCert -> Term nat (S m+n) -> Term nat n -> NCert -> run NCert.


Definition normal_record stage m n d (t:Term nat(S m+n)) (u:Term nat n) du out charge cs extra :=
  wrap NormalCall (fields stage m n (encode_term t) (encodeN d)
    (encode_term u) (encodeN du) (optional encodeN out) extra) out charge cs.
Definition atomic_record stage m n d (t:Term nat(S m+n)) (u:Term nat n) du out charge cs extra :=
  wrap AtomicCall (fields stage m n (encode_term t) (encodeA d)
    (encode_term u) (encodeN du) (optional encode_atomic out) extra) out charge cs.
Definition step_record stage m n d (t:Term nat(S m+n)) (u:Term nat n) du out charge cs extra :=
  wrap StepCall (fields stage m n (encode_term t) (encodeW d)
    (encode_term u) (encodeN du) (optional encodeW out) extra) out charge cs.
Definition app_record stage n d (t u:Term nat n) du out charge cs extra :=
  wrap AppCall (fields stage 0 n (encode_term t) (encodeN d)
    (encode_term u) (encodeN du) (optional encodeN out) extra) out charge cs.

Definition pair_out {A B D}(f:A->B->D)(a:option A)(b:option B) :=
  match a,b with Some x,Some y=>Some(f x y)|_,_=>None end.

Fixpoint subN_run_with stage (ap:AppRun) (d:NCert) {m n}
  (t:Term nat(S m+n))(u:Term nat n)(du:NCert) {struct d} : run NCert :=
  let done := normal_record stage m n d t u du in
  match d with
  | NAtomic a =>
      let x:=subA_run_with stage ap a t u du in
      done(option_map forget_atomic(outcome x))0[child x][]
  | NLambda da db =>
      match t with
      | lam A b =>
          let x:=subN_run_with stage ap da A u du in
          let y:=@subN_run_with stage ap db (S m)n b u du in
          done(pair_out NLambda(outcome x)(outcome y))0[child x;child y][]
      | _=>done None 0[][]
      end
  | NExpand w q =>
      let '(v,c):=witness_target_costed t w in
      let extra:=[optional encode_term v] in
      match v with
      | None=>done None c[]extra
      | Some v=>
          let x:=subW_run_with stage ap w t u du in
          let y:=subN_run_with stage ap q v u du in
          done(pair_out NExpand(outcome x)(outcome y))c[child x;child y]extra
      end
  end
with subA_run_with stage (ap:AppRun) (d:ACert) {m n}
  (t:Term nat(S m+n))(u:Term nat n)(du:NCert) {struct d} : run atomic_or_normal :=
  let done:=atomic_record stage m n d t u du in
  match d with
  | ASort=>match t with
      | 𝓤 _=>done(Some(inl ASort))0[][]
      | _=>done None 0[][] end
  | AVar=>match t with
      | var i=>done(Some(match cut_variable m n i with
            |Some _=>inl AVar|None=>inr du end))(S m)[][]
      | _=>done None 0[][] end
  | AProduct da db=>match t with
      | Π A B=>
          let x:=subN_run_with stage ap da A u du in
          let y:=@subN_run_with stage ap db (S m)n B u du in
          done(pair_out(fun a b=>inl(AProduct a b))(outcome x)(outcome y))0[child x;child y][]
      | _=>done None 0[][] end
  | AApplication df dx=>match t with
      | app f x=>
          let h:=subA_run_with stage ap df f u du in
          let a:=subN_run_with stage ap dx x u du in
          match outcome h,outcome a with
          | Some(inl q),Some qx=>done(Some(inl(AApplication q qx)))0[child h;child a][]
          | Some(inr q),Some qx=>
              let '(f',cf):=subst_at_costed m n f u in
              let '(x',cx):=subst_at_costed m n x u in
              let z:=ap (m+n) q f' x' qx in
              done(option_map (@inr ACert NCert)(outcome z))(cf+cx)[child h;child a;child z][]
          | _,_=>done None 0[child h;child a][]
          end
      | _=>done None 0[][] end
  end
with subW_run_with stage (ap:AppRun) (d:WCert) {m n}
  (t:Term nat(S m+n))(u:Term nat n)(du:NCert) {struct d} : run WCert :=
  let done:=step_record stage m n d t u du in
  match d with
  | WBeta da dx=>match t with
      | app(lam A b)x=>
          let a:=subN_run_with stage ap da A u du in
          let v:=subN_run_with stage ap dx x u du in
          done(pair_out WBeta(outcome a)(outcome v))0[child a;child v][]
      | _=>done None 0[][] end
  | WFunction w=>match t with
      | app f x=>let h:=subW_run_with stage ap w f u du in
          done(option_map WFunction(outcome h))0[child h][]
      | _=>done None 0[][] end
  end.

Definition sub_run stage (ap:AppRun) : SubRun :=
  fun m n d t u du=>@subN_run_with stage ap d m n t u du.
Fixpoint app_run_with stage (sb:SubRun)(df:NCert){n}
  (f u:Term nat n)(du:NCert){struct df}:run NCert :=
  let done:=app_record stage n df f u du in
  match df with
  | NAtomic a=>done(Some(NAtomic(AApplication a du)))0[][]
  | NLambda da db=>match f with
      | lam A b=>let q:=sb 0 n db b u du in
          done(option_map(fun q=>NExpand(WBeta da du)q)(outcome q))0[child q][]
      | _=>done None 0[][] end
  | NExpand w q=>
      let '(g,c):=witness_target_costed f w in
      let extra:=[optional encode_term g] in
      match g with
      | None=>done None c[]extra
      | Some g=>let d:=app_run_with stage sb q g u du in
          done(option_map(fun d=>NExpand(WFunction w)d)(outcome d))c[child d]extra
      end
  end.
Definition app_run stage(sb:SubRun):AppRun :=
  fun n d f u du=>@app_run_with stage sb d n f u du.
Definition reject_run : AppRun :=
  fun n d f u du=>app_record 0 n d f u du None 0[][].
Fixpoint workers_run stage : (AppRun*SubRun)%type :=
  match stage with
  | 0=>(reject_run,sub_run 0 reject_run)
  | S r=>let ap:=app_run (S r)(snd(workers_run r)) in
      (ap,sub_run (S r)ap)
  end.
Definition apply_run stage : AppRun := fst(workers_run stage).
Definition substitute_run stage : SubRun := snd(workers_run stage).


Definition AppErases (ap:AppRun)(raw:AppWorker) :=
  forall n d f u du, outcome(ap n d f u du)=raw n d f u du.
Definition SubErases (sb:SubRun)(raw:SubWorker) :=
  forall m n d t u du, outcome(sb m n d t u du)=raw m n d t u du.

Theorem sub_runs_erasure stage ap raw : AppErases ap raw ->
 (forall d m n t u du,
   outcome(@subN_run_with stage ap d m n t u du)=@subN_with raw d m n t u du) /\
 (forall d m n t u du,
   outcome(@subA_run_with stage ap d m n t u du)=@subA_with raw d m n t u du) /\
 (forall d m n t u du,
   outcome(@subW_run_with stage ap d m n t u du)=@subW_with raw d m n t u du).
Proof.
 intro HA;apply certificates_induction.
 - intros a IH m n t u du.
   cbn[subN_run_with subN_with normal_record wrap outcome]. now rewrite IH.
 - intros da IHA db IHB m n t u du;destruct t;
   cbn[subN_run_with subN_with normal_record wrap outcome];try reflexivity.
   now rewrite IHA,IHB.
 - intros w IHW q IHQ m n t u du.
   pose proof(witness_target_costed_correct w _ t)as HT.
   cbn[subN_run_with subN_with].
   destruct(witness_target_costed t w)as[v c]eqn:E;cbn in HT.
   change(v=@witness_target(S m+n)t w)in HT. rewrite <-HT;destruct v;cbn[normal_record wrap outcome];try reflexivity.
   now rewrite IHW,IHQ.
 - intros m n t u du;destruct t;reflexivity.
 - intros m n t u du;destruct t;
   cbn[subA_run_with subA_with atomic_record wrap outcome];try reflexivity.
   destruct(cut_variable m n f);reflexivity.
 - intros da IHA db IHB m n t u du;destruct t;
   cbn[subA_run_with subA_with atomic_record wrap outcome];try reflexivity.
   now rewrite IHA,IHB.
 - intros df IHF dx IHX m n t u du;destruct t;
   cbn[subA_run_with subA_with atomic_record wrap outcome];try reflexivity.
   rewrite IHF,IHX.
   destruct(subA_with raw df t1 u du)as[[a|q]|]eqn:EH;
   destruct(subN_with raw dx t2 u du)as[x|]eqn:EX;try reflexivity.
   pose proof(subst_at_costed_correct m n t1 u)as EF.
   pose proof(subst_at_costed_correct m n t2 u)as EU.
   destruct(subst_at_costed m n t1 u)as[f' cf]eqn:E1.
   destruct(subst_at_costed m n t2 u)as[x' cx]eqn:E2.
   cbn in EF,EU;fold Nat.add in EF,EU;subst f' x';cbn[wrap outcome]. now rewrite HA.
 - intros da IHA dx IHX m n t u du;destruct t;try reflexivity.
   destruct t1;cbn[subW_run_with subW_with step_record wrap outcome];try reflexivity.
   now rewrite IHA,IHX.
 - intros w IH m n t u du;destruct t;
   cbn[subW_run_with subW_with step_record wrap outcome];try reflexivity.
   now rewrite IH.
Qed.

Theorem app_run_erasure stage sb raw : SubErases sb raw ->
 AppErases(app_run stage sb)(app_worker raw).
Proof.
 intros HS n df;revert n;induction df as[a|da IHA db IHB|w q IH];intros n f u du.
 - reflexivity.
 - destruct f;cbn[app_run app_run_with app_worker app_with app_record wrap outcome];try reflexivity.
   now rewrite HS.
 - pose proof(witness_target_costed_correct w n f)as HT.
   cbn[app_run app_run_with app_worker app_with].
   destruct(witness_target_costed f w)as[g c]eqn:E;cbn in HT.
   rewrite <-HT;destruct g;cbn[app_record wrap outcome];try reflexivity.
   apply f_equal;apply IH.
Qed.
Corollary sub_run_erasure stage ap raw : AppErases ap raw ->
 SubErases(sub_run stage ap)(sub_worker raw).
Proof. intros H m n d t u du;exact(proj1(sub_runs_erasure stage ap raw H)d m n t u du). Qed.

Theorem workers_run_erasure stage :
 AppErases(fst(workers_run stage))(fst(workers stage)) /\
 SubErases(snd(workers_run stage))(snd(workers stage)).
Proof.
 induction stage as[|stage[HA HS]];cbn[workers_run workers fst snd].
 - assert(H:AppErases reject_run reject_app)by(intros n d f u du;reflexivity).
   split;[exact H|now apply sub_run_erasure].
 - assert(H:AppErases(app_run(S stage)(snd(workers_run stage)))
     (app_worker(snd(workers stage))))by(now apply app_run_erasure).
   split;[exact H|now apply sub_run_erasure].
Qed.
Corollary apply_run_erasure stage : AppErases(apply_run stage)(apply_at stage).
Proof. apply workers_run_erasure. Qed.
Corollary substitute_run_erasure stage : SubErases(substitute_run stage)(substitute_at stage).
Proof. apply workers_run_erasure. Qed.


(** Successful substitution checks its source even when the callback itself
    has no safety property. Application does not have this source property. *)
Theorem source_success_any_callback ap :
 (forall d m n t u du, @subN_with ap d m n t u du<>None -> checkN t d=true) /\
 (forall d m n t u du, @subA_with ap d m n t u du<>None -> checkA t d=true) /\
 (forall d m n t u du, @subW_with ap d m n t u du<>None -> checkW t d=true).
Proof.
 apply certificates_induction.
 - intros a IH m n t u du H;cbn[subN_with checkN]in *.
   change(option_map forget_atomic(@subA_with ap a m n t u du)<>None)in H.
   destruct(subA_with ap a t u du)eqn:E;try (cbn in H;congruence).
   apply(IH m n t u du);rewrite E;discriminate.
 - intros da IHA db IHB m n t u du H;destruct t;
   cbn[subN_with checkN]in *;try (cbn in H;congruence).
   destruct(subN_with ap da t1 u du)eqn:EA;
   destruct(@subN_with ap db (S m)n t2 u du)eqn:EB;try (cbn in H;congruence).
   apply andb_true_iff;split;[apply(IHA m n t1 u du)|apply(IHB(S m)n t2 u du)];
   [rewrite EA|rewrite EB];discriminate.
 - intros w IHW q IHQ m n t u du H;cbn[subN_with checkN]in *.
   destruct(witness_target t w)as[v|]eqn:ET;try (cbn in H;congruence).
   destruct(subW_with ap w t u du)eqn:EW;
   destruct(subN_with ap q v u du)eqn:EQ;try (cbn in H;congruence).
   apply andb_true_iff;split;[apply(IHW m n t u du)|apply(IHQ m n v u du)];
   [rewrite EW|rewrite EQ];discriminate.
 - intros m n t u du H;destruct t;cbn[subA_with checkA]in *;congruence.
 - intros m n t u du H;destruct t;cbn[subA_with checkA]in *;congruence.
 - intros da IHA db IHB m n t u du H;destruct t;
   cbn[subA_with checkA]in *;try (cbn in H;congruence).
   destruct(subN_with ap da t1 u du)eqn:EA;
   destruct(@subN_with ap db (S m)n t2 u du)eqn:EB;try (cbn in H;congruence).
   apply andb_true_iff;split;[apply(IHA m n t1 u du)|apply(IHB(S m)n t2 u du)];
   [rewrite EA|rewrite EB];discriminate.
 - intros df IHF dx IHX m n t u du H;destruct t;
   cbn[subA_with checkA]in *;try (cbn in H;congruence).
   destruct(subA_with ap df t1 u du)as[[a|q]|]eqn:EF;
   destruct(subN_with ap dx t2 u du)as[x|]eqn:EX;try (cbn in H;congruence).
   all:apply andb_true_iff;split;[apply(IHF m n t1 u du)|apply(IHX m n t2 u du)];
       [rewrite EF|rewrite EX];discriminate.
 - intros da IHA dx IHX m n t u du H;destruct t;
   cbn[subW_with checkW]in *;try (cbn in H;congruence).
   destruct t1;cbn[subW_with checkW]in *;try (cbn in H;congruence).
   destruct(subN_with ap da t1_1 u du)eqn:EA;
   destruct(subN_with ap dx t2 u du)eqn:EX;try (cbn in H;congruence).
   apply andb_true_iff;split;[apply(IHA m n t1_1 u du)|apply(IHX m n t2 u du)];
   [rewrite EA|rewrite EX];discriminate.
 - intros w IH m n t u du H;destruct t;cbn[subW_with checkW]in *;try (cbn in H;congruence).
   destruct(subW_with ap w t1 u du)eqn:E;try (cbn in H;congruence).
   apply(IH m n t1 u du);rewrite E;discriminate.
Qed.

End PositiveNormalizationExecution.
Print Assumptions PositiveNormalizationExecution.sub_runs_erasure.
Print Assumptions PositiveNormalizationExecution.workers_run_erasure.
Print Assumptions PositiveNormalizationExecution.apply_run_erasure.
Print Assumptions PositiveNormalizationExecution.substitute_run_erasure.

Print Assumptions PositiveNormalizationExecution.source_success_any_callback.

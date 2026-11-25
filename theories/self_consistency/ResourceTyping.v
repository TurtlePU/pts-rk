(** Independent non-idempotent resource typing over ORIGINAL annotated terms.
    Context lists retain one entry per occurrence. They are ordered
    representatives of multisets, not idempotent sets. No original PTS typing
    or normalization premise occurs. The selected inert sort is a parameter. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.SelfConsistency Require Import StructuralCodes.
Import ListNotations.

Module ResourceTyping.
Definition rnil : code := Atom GEmpty.
Definition rcons (d ds:code) := Pair (Atom GExtend) (Pair d ds).
Definition ground : code := Atom NZero.
Definition arrow (As B:code) := Pair (Atom TPi) (Pair As B).
Definition rvar (A:code) := Pair (Atom CVar) A.
Definition rconst : code := Atom CSort.
Definition rabs (d:code) := Pair (Atom CAbstraction) d.
Definition rapp (f ds:code) := Pair (Atom CApplication) (Pair f ds).
Definition tag_eq_dec : forall a b:tag, {a=b}+{a<>b}.
Proof. decide equality. Defined.
Definition code_eq_dec : forall a b:code, {a=b}+{a<>b}.
Proof. decide equality; apply tag_eq_dec. Defined.
Definition code_eqb a b := if code_eq_dec a b then true else false.
Lemma code_eqb_exact a b : code_eqb a b=true <-> a=b.
Proof. unfold code_eqb; destruct(code_eq_dec a b); intuition discriminate. Qed.
Lemma code_eqb_refl a : code_eqb a a=true.
Proof. apply code_eqb_exact; reflexivity. Qed.

Fixpoint typeb (A:code) : bool :=
  match A with
  | Atom NZero => true
  | Pair (Atom TPi) (Pair As B) => typesb As && typeb B
  | _ => false
  end
with typesb (As:code) : bool :=
  match As with
  | Atom GEmpty => true
  | Pair (Atom GExtend) (Pair A As) => typeb A && typesb As
  | _ => false
  end.
Inductive TypeForm : code -> Prop :=
| form_ground : TypeForm ground
| form_arrow As B : TypesForm As -> TypeForm B -> TypeForm(arrow As B)
with TypesForm : code -> Prop :=
| form_nil : TypesForm rnil
| form_cons A As : TypeForm A -> TypesForm As -> TypesForm(rcons A As).

Scheme type_form_ind := Induction for TypeForm Sort Prop
with types_form_ind := Induction for TypesForm Sort Prop.
Combined Scheme forms_ind from type_form_ind,types_form_ind.
Lemma forms_complete :
  (forall A,TypeForm A->typeb A=true) /\
  (forall As,TypesForm As->typesb As=true).
Proof. apply forms_ind; intros; cbn; try reflexivity; now rewrite H,H0. Qed.
Lemma forms_sound : forall c,
  (typeb c=true->TypeForm c) /\ (typesb c=true->TypesForm c).
Proof.
  fix IH 1; intro c; split.
  - destruct c as[t|h args].
    + destruct t; cbn; intro H; try discriminate; constructor.
    + destruct h as[t|h a]; [|discriminate].
      destruct t; try discriminate.
      destruct args as[t|As B]; [discriminate|].
      cbn; rewrite andb_true_iff; intros [HA HB].
      constructor; [apply (proj2(IH As))|apply(proj1(IH B))]; assumption.
  - destruct c as[t|h args].
    + destruct t; cbn; intro H; try discriminate; constructor.
    + destruct h as[t|h a]; [|discriminate].
      destruct t; try discriminate.
      destruct args as[t|A As]; [discriminate|].
      cbn; rewrite andb_true_iff; intros [HA HB].
      constructor; [apply (proj1(IH A))|apply(proj2(IH As))]; assumption.
Qed.
Lemma typeb_exact A : typeb A=true <-> TypeForm A.
Proof. split; [apply(proj1(forms_sound A))|apply(proj1 forms_complete)]. Qed.
Lemma typesb_exact As : typesb As=true <-> TypesForm As.
Proof. split; [apply(proj2(forms_sound As))|apply(proj2 forms_complete)]. Qed.

Definition context := list(nat*code).
Fixpoint bound (G:context) : code :=
  match G with
  | [] => rnil
  | (0,A)::G => rcons A (bound G)
  | (S _,_)::G => bound G
  end.
Fixpoint outer (G:context) : context :=
  match G with
  | [] => []
  | (0,_)::G => outer G
  | (S i,A)::G => (i,A)::outer G
  end.
Definition shifted (G:context) : context := map(fun p=>(S(fst p),snd p))G.
Definition judgment := (context*code)%type.

Fixpoint check_args (check:code->option judgment)(As ds:code){struct As}:option context :=
  match As,ds with
  | Atom GEmpty,Atom GEmpty => Some []
  | Pair(Atom GExtend)(Pair A As'),Pair(Atom GExtend)(Pair q ds') =>
    match check q,check_args check As' ds' with
    | Some(D,T),Some E => if code_eqb T A then Some(D++E) else None
    | _,_=>None end
  | _,_=>None end.

Fixpoint infer (selected:nat) {n} (M:Term nat n) (d:code) {struct M} : option judgment :=
  match M with
  | 𝓤 r => match d with Atom CSort => if Nat.eqb r selected then Some([],ground) else None | _=>None end
  | var i => match d with Pair (Atom CVar) A => if typeb A then Some([(fin_number i,A)],A) else None | _=>None end
  | Π _ _ => None
  | lam annotation body =>
      match d with Pair (Atom CAbstraction) p =>
        match infer selected body p with
        | Some(G,B) => Some(outer G,arrow(bound G)B)
        | None=>None end
      | _=>None end
  | app f u =>
      match d with Pair (Atom CApplication) (Pair p ds) =>
        match infer selected f p with
        | Some(G,Pair(Atom TPi)(Pair As B)) =>
          match check_args (infer selected u) As ds with Some D=>Some(G++D,B)|None=>None end
        | _=>None end
      | _=>None end
  end.

Definition infer_args selected {n}(u:Term nat n)(As ds:code):option context :=
  check_args (infer selected u) As ds.

Inductive Derives (selected:nat) : forall n,context->Term nat n->code->Prop :=
| resource_constant n : Derives selected n [] (𝓤 selected) ground
| resource_variable n (i:Fin n) A : TypeForm A -> Derives selected n [(fin_number i,A)] (var i) A
| resource_lambda n G (annotation:Term nat n) body B :
    Derives selected (S n) G body B ->
    Derives selected n (outer G) (lam annotation body) (arrow(bound G)B)
| resource_application n G D (f u:Term nat n) As B :
    Derives selected n G f (arrow As B) -> Arguments selected n D u As ->
    Derives selected n (G++D) (app f u) B
with Arguments (selected:nat) : forall n,context->Term nat n->code->Prop :=
| arguments_nil n (u:Term nat n) : Arguments selected n [] u rnil
| arguments_cons n G D (u:Term nat n) A As :
    Derives selected n G u A -> Arguments selected n D u As ->
    Arguments selected n (G++D) u (rcons A As).

Lemma infer_application selected n (f u:Term nat n) df ds G As B :
  infer selected f df=Some(G,arrow As B) ->
  infer selected (app f u) (rapp df ds)=
    match infer_args selected u As ds with Some D=>Some(G++D,B)|None=>None end.
Proof. intro H; cbn[infer rapp]; rewrite H; reflexivity. Qed.

Lemma infer_args_sound selected n (u:Term nat n) :
  (forall d G A,infer selected u d=Some(G,A)->Derives selected n G u A) ->
  forall As ds G,infer_args selected u As ds=Some G->Arguments selected n G u As.
Proof.
  intro Hu; fix IH 1; intros As ds G H.
  destruct As as[t|h fields].
  - destruct t; try discriminate.
    destruct ds as[t|h a]; [destruct t; try discriminate|discriminate].
    inversion H; constructor.
  - destruct h as[t|h a]; [destruct t; try discriminate|discriminate].
    destruct fields as[t|A As]; [discriminate|].
    destruct ds as[t|h fields]; [discriminate|].
    destruct h as[t|h a]; [destruct t; try discriminate|discriminate].
    destruct fields as[t|d rest]; [discriminate|].
    cbn[infer_args check_args] in H.
    fold(infer_args selected u As rest) in H.
    destruct(infer selected u d) as[[D T]|] eqn:Hd; [|discriminate].
    destruct(infer_args selected u As rest) as[E|] eqn:Hr; [|discriminate].
    destruct(code_eqb T A) eqn:He; [|discriminate].
    apply code_eqb_exact in He; subst T; inversion H; subst G.
    constructor; [eapply Hu;exact Hd|eapply IH;exact Hr].
Qed.

Theorem infer_sound selected n (M:Term nat n) : forall d G A,
  infer selected M d=Some(G,A)->Derives selected n G M A.
Proof.
  induction M as[n r|n D IHD B IHB|n i|n Ann IHA b IHb|n f IHf u IHu]; intros d G A H.
  - destruct d as[t|h a]; [destruct t; try discriminate|discriminate].
    cbn[infer] in H; destruct(Nat.eqb r selected) eqn:He; [|discriminate].
    apply Nat.eqb_eq in He; subst r; inversion H; constructor.
  - discriminate.
  - destruct d as[t|h A']; [discriminate|].
    destruct h as[t|h a]; [destruct t; try discriminate|discriminate].
    cbn[infer] in H; destruct(typeb A') eqn:Ha; [|discriminate].
    inversion H; subst; constructor; now apply typeb_exact.
  - destruct d as[t|h p]; [discriminate|].
    destruct h as[t|h a]; [destruct t; try discriminate|discriminate].
    cbn[infer] in H; destruct(infer selected b p) as[[D T]|] eqn:Hp; [|discriminate].
    inversion H; subst; constructor; eapply IHb; exact Hp.
  - destruct d as[t|h fields]; [discriminate|].
    destruct h as[t|h a]; [destruct t; try discriminate|discriminate].
    destruct fields as[t|df ds]; [discriminate|].
    cbn[infer] in H; destruct(infer selected f df) as[[D T]|] eqn:Hf; [|discriminate].
    destruct T as[t|h fields]; [discriminate|].
    destruct h as[t|h a]; [destruct t; try discriminate|discriminate].
    destruct fields as[t|As B]; [discriminate|].
    change (match infer_args selected u As ds with Some E=>Some(D++E,B)|None=>None end=Some(G,A)) in H.
    destruct(infer_args selected u As ds) as[E|] eqn:Hs; [|discriminate].
    inversion H; subst; eapply resource_application.
    + eapply IHf; exact Hf.
    + eapply infer_args_sound; [exact IHu|exact Hs].
Qed.

Scheme resource_derives_ind := Induction for Derives Sort Prop
with resource_arguments_ind := Induction for Arguments Sort Prop.
Combined Scheme resource_ind from resource_derives_ind,resource_arguments_ind.
Theorem infer_complete selected :
  (forall n G M A,Derives selected n G M A -> exists d,infer selected M d=Some(G,A)) /\
  (forall n G u As,Arguments selected n G u As -> exists ds,infer_args selected u As ds=Some G).
Proof.
  apply resource_ind; intros.
  - exists rconst; cbn[infer rconst]; now rewrite Nat.eqb_refl.
  - exists(rvar A); cbn[infer rvar]; now rewrite (proj2(typeb_exact A) t).
  - destruct H as[cert Hd]; exists(rabs cert); cbn[infer rabs]; now rewrite Hd.
  - destruct H as[df Hf]; destruct H0 as[ds Hs].
    exists(rapp df ds); rewrite(infer_application _ _ _ _ _ _ _ _ _ Hf),Hs; reflexivity.
  - exists rnil; reflexivity.
  - destruct H as[cert Hd]; destruct H0 as[ds Hs].
    exists(rcons cert ds); cbn[infer_args check_args rcons]; unfold infer_args in Hs; now rewrite Hd,Hs,code_eqb_refl.
Qed.
Theorem infer_exact selected n G (M:Term nat n) A :
  (exists d,infer selected M d=Some(G,A)) <-> Derives selected n G M A.
Proof. split; [intros[d H];eapply infer_sound;exact H|apply(proj1(infer_complete selected))]. Qed.

Definition infer_raw selected n (source proof:code) : option judgment :=
  match decode_term source n with Some M=>infer selected M proof|None=>None end.
Definition valid selected n source proof : bool :=
  match infer_raw selected n source proof with Some _=>true|None=>false end.
Lemma infer_raw_quote selected n (M:Term nat n) d :
  infer_raw selected n (encode_term M) d=infer selected M d.
Proof. unfold infer_raw; rewrite term_roundtrip; reflexivity. Qed.

Theorem infer_raw_sound selected n source proof G A :
  infer_raw selected n source proof=Some(G,A) ->
  exists M:Term nat n,decode_term source n=Some M /\ Derives selected n G M A.
Proof.
  unfold infer_raw; destruct(decode_term source n) as[M|] eqn:HM; [|discriminate].
  intro H; exists M; split; [reflexivity|eapply infer_sound;exact H].
Qed.
Theorem infer_raw_complete selected n G (M:Term nat n) A :
  Derives selected n G M A -> exists proof,
  infer_raw selected n (encode_term M) proof=Some(G,A).
Proof.
  intro H; destruct(proj1(infer_complete selected) n G M A H)as[d Hd].
  exists d; now rewrite infer_raw_quote.
Qed.
Theorem malformed_source_rejected selected n source proof :
  decode_term source n=None -> valid selected n source proof=false.
Proof. intro H; unfold valid,infer_raw; now rewrite H. Qed.
Theorem empty_arguments_unchecked selected n (u:Term nat n) :
  infer_args selected u rnil rnil=Some [].
Proof. reflexivity. Qed.

Print Assumptions infer_sound.
Print Assumptions infer_complete.
Print Assumptions infer_raw_sound.
Print Assumptions infer_raw_complete.

End ResourceTyping.

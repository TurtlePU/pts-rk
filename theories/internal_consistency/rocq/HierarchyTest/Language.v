(** Two arithmetic coordinates per H variable. The second coordinate is
    the Ackermann code of its hierarchy value. Both H proof lines use this
    single compositional translation, including the quantifiers in subset. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Syntax.
From Robinson Require FiniteFold.
From Uniform Require Language Selector.
From UniformTarget Require Cut.
From UniformTest Require Order.
From UniformEmpty Require Carrier.
From HierarchyTest Require Graphs.
Import FirstOrder FunctionalSyntax.
Module H := Hw.Syntax.
Module L := Uniform.Language.

Inductive statement :=
| same (x y : L.expr)
| entry (x h y k : L.expr)
| accepts (x h : L.expr)
| good_name (x : L.expr)
| both (p q : statement)
| either (p q : statement)
| bot
| arrow (p q : statement)
| all (i : nat) (p : statement).
Definition notp p := arrow p bot.
Definition andp p q := notp (arrow p (notp q)).
Definition coordinate := (L.expr * L.expr)%type.
Definition full (p : coordinate) : coordinate := (snd p,snd p).
Fixpoint value (env : nat -> coordinate) (t : H.term) : coordinate :=
 match t with
 | H.Var i => env i
 | H.Fn1 0 u => full (value env u)
 | _ => (L.N 0,L.N 0)
 end.
Definition push {X} (x:X) (env:nat->X) i := match i with O=>x | S j=>env j end.
Fixpoint translate (fresh:nat) (env:nat->coordinate) (p:H.formula) : statement :=
 match p with
 | H.Eq u v => let (x,h) := value env u in let (y,k) := value env v in andp (same x y) (same h k)
 | H.Rel2 0 u v => let (x,h) := value env u in let (y,k) := value env v in entry x h y k
 | H.Imp a b => arrow (translate fresh env a) (translate fresh env b)
 | H.Not a => notp (translate fresh env a)
 | H.All b => let x := L.V fresh in let h := L.V (S fresh) in
   all fresh (all (S fresh) (arrow (accepts x h) (translate (S(S fresh)) (push (x,h) env) b)))
 | _ => bot
 end.
Definition origin (_:nat) : coordinate := (L.N 0,L.N 0).
Fixpoint read {n} (c:Carrier.carrier n) (env:nat->term n) p : formula n :=
 match p with
 | same x y => equal (L.tm env x) (L.tm env y)
 | entry x h y k => Graphs.member (L.tm env x) (L.tm env h) (L.tm env y) (L.tm env k)
 | accepts x h => Graphs.admitted c (L.tm env x) (L.tm env h)
 | good_name x => Selector.good (L.tm env x)
 | both a b => conjunction (read c env a) (read c env b)
 | either a b => disjunction (read c env a) (read c env b)
 | bot => falsity
 | arrow a b => implication (read c env a) (read c env b)
 | all i b => universal (read (Carrier.lift c) (L.up env i) b)
 end.
Definition sentence {n} c p := @read n c L.empty (translate 0 origin p).

Definition carrier_sub {n k} (f:Fin n->term k) (c:Carrier.carrier n) : Carrier.carrier k :=
 match c with Carrier.segment cap=>Carrier.segment(tsubst f cap) | Carrier.cut=>Carrier.cut end.
Lemma carrier_lift {n k} (f:Fin n->term k) c :
 carrier_sub (lift_sub f) (Carrier.lift c) = Carrier.lift (carrier_sub f c).
Proof. destruct c; cbn; [rewrite L.lift_tm|];reflexivity. Qed.
Lemma base_sub {n k} (f:Fin n->term k) c x :
 fsubst f (Carrier.domain c x) = Carrier.domain (carrier_sub f c) (tsubst f x).
Proof. destruct c; [reflexivity|apply Cut.good_sub]. Qed.
Lemma level_sub {n k} (f:Fin n->term k) a b :
 fsubst f (Selector.level a b) = Selector.level (tsubst f a) (tsubst f b).
Proof. apply L.fm_sub; intro i. unfold Selector.valuation,L.set,L.empty.
 destruct (Nat.eqb i 1),(Nat.eqb i 11),(Nat.eqb i 0);reflexivity. Qed.
Local Opaque Selector.level Selector.good.
Lemma band_sub {n k} (f:Fin n->term k) x h :
 fsubst f (Graphs.band x h) = Graphs.band (tsubst f x) (tsubst f h).
Proof. unfold Graphs.band. cbn [fsubst tsubst].
 rewrite (level_sub (lift_sub (lift_sub f)) _ _).
 rewrite (level_sub (lift_sub (lift_sub f)) _ _).
 rewrite (L.lift_tm (lift_sub f) (trename fsucc h)), (L.lift_tm (lift_sub f) (trename fsucc x)).
 cbn [tsubst lift_sub fin_match].
 repeat rewrite (L.lift_tm (lift_sub f) (trename fsucc h)).
 rewrite (L.lift_tm f h),(L.lift_tm f x). reflexivity. Qed.
Local Opaque Graphs.band Carrier.domain.
Lemma slot_sub {n k} (f:Fin n->term k) c x h :
 fsubst f (Graphs.self_band c x h) = Graphs.self_band (carrier_sub f c) (tsubst f x) (tsubst f h).
Proof. unfold Graphs.self_band;cbn [fsubst];now rewrite base_sub,!band_sub. Qed.
Local Opaque Graphs.self_band.
Lemma only_sub {n k} (f:Fin n->term k) c x h :
 fsubst f (Graphs.only_band c x h) = Graphs.only_band (carrier_sub f c) (tsubst f x) (tsubst f h).
Proof. unfold Graphs.only_band;cbn [fsubst tsubst];now rewrite slot_sub,carrier_lift,!L.lift_tm. Qed.
Local Opaque Graphs.only_band.
Lemma selected_sub {n k} (f:Fin n->term k) c x h :
 fsubst f (Graphs.selected_band c x h) = Graphs.selected_band (carrier_sub f c) (tsubst f x) (tsubst f h).
Proof. unfold Graphs.selected_band;cbn [fsubst];now rewrite slot_sub,!only_sub. Qed.
Local Opaque Graphs.selected_band.
Lemma any_sub {n k} (f:Fin n->term k) c x :
 fsubst f (Graphs.any_band c x) = Graphs.any_band (carrier_sub f c) (tsubst f x).
Proof. unfold Graphs.any_band;cbn [fsubst];now rewrite selected_sub,carrier_lift,L.lift_tm. Qed.
Local Opaque Graphs.any_band.
Lemma row_sub {n k} (f:Fin n->term k) c x h :
 fsubst f (Graphs.row c x h) = Graphs.row (carrier_sub f c) (tsubst f x) (tsubst f h).
Proof. unfold Graphs.row,neg;cbn [fsubst];now rewrite base_sub,selected_sub,any_sub. Qed.
Local Opaque Graphs.row.
Lemma admit_sub {n k} (f:Fin n->term k) c x h :
 fsubst f (Graphs.admitted c x h) = Graphs.admitted (carrier_sub f c) (tsubst f x) (tsubst f h).
Proof. unfold Graphs.admitted;cbn [fsubst];now rewrite !row_sub. Qed.
Lemma bit_sub {n k} (f:Fin n->term k) x y :
 fsubst f (Graphs.bit x y) = Graphs.bit (tsubst f x) (tsubst f y).
Proof. apply L.fm_sub. intros i;destruct (i =? 16);reflexivity. Qed.
Local Opaque Graphs.bit.
Lemma edge_sub {n k} (f:Fin n->term k) x h y j :
 fsubst f (Graphs.member x h y j) = Graphs.member (tsubst f x) (tsubst f h) (tsubst f y) (tsubst f j).
Proof. unfold Graphs.member,Order.member,neg;cbn [fsubst];now rewrite bit_sub. Qed.
Local Opaque Graphs.admitted Graphs.member.
Lemma read_sub {n k} (f:Fin n->term k) c env new p (E:forall i,tsubst f(env i)=new i) :
 fsubst f (read c env p) = read (carrier_sub f c) new p.
Proof.
 revert n k f c env new E;induction p; intros;cbn [read fsubst].
 - f_equal;apply L.tm_sub,E.
 - rewrite edge_sub;f_equal;apply L.tm_sub,E.
 - rewrite admit_sub;f_equal;apply L.tm_sub,E.
 - rewrite Cut.good_sub;f_equal;apply L.tm_sub,E.
 - f_equal;auto.
 - f_equal;auto.
 - reflexivity.
 - f_equal;auto.
 - f_equal;rewrite <-carrier_lift. apply IHp. intro j;unfold L.up,L.set;
   destruct (j =? i);[reflexivity|now rewrite L.lift_tm,E].
Qed.
Lemma all_at {n} G (c:Carrier.carrier n) env i p t :
 derives G (read c env (all i p)) -> derives G (read c (L.set env i t) p).
Proof.
 intro u. pose proof (universal_elim _ _ _ t u) as h. unfold instantiate in h.
 erewrite read_sub in h.
 - replace (carrier_sub (fin_match t variable) (Carrier.lift c)) with c in h;[exact h|].
   destruct c;cbn;[rewrite FiniteFold.instance_shift_term|];reflexivity.
 - intro j;unfold L.up,L.set;destruct (j=?i);[reflexivity|apply FiniteFold.instance_shift_term].
Qed.
Print Assumptions all_at.

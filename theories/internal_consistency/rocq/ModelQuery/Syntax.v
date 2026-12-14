From Stdlib Require Import Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language.
From UniformTarget Require Cut.
From ModelData Require Lookup.
From ModelChoice Require Rows.
From ModelQuery Require Import Physical World.
Import ListNotations FirstOrder FunctionalSyntax.

Inductive query := atom(a:relation)(i j:nat) | no(p:query) | arr(p q:query) | every(p:query).
Fixpoint scoped p n := match p with
 | atom _ i j => i<n /\ j<n | no a=>scoped a n
 | arr a b=>scoped a n /\ scoped b n | every a=>scoped a(S n) end.
Fixpoint depth p := match p with atom _ _ _=>0 | no a=>depth a
 | arr a b=>Nat.max(depth a)(depth b) |every a=>S(depth a) end.
Definition at_slot {n}(rho:list(term n)) i := nth i rho zero.
Lemma nth_map {n m}(f:term n->term m) rho i (z:f zero=zero):
 f(at_slot rho i)=at_slot(map f rho)i.
Proof. unfold at_slot;revert i;induction rho;intros [|i];cbn;auto. Qed.
Definition pred {n}(b:nat->term n)a x y:=match a with
 | same=>equal x y |member=>Lookup.row(b 5)(b 6)x y |hierarchy=>Lookup.row(b 5)(b 11)x y end.
Definition inc w (r e:term(dim w)):=Lookup.row(bank w 3)(bank w 4)r e.
Definition dig w (e i x:term(dim w)):=Lookup.row(bank w 13)(bank w 14)
 (addition(multiplication(addition e i)(addition e i))e)x.
Definition update w (e x z:term(dim w)):=fm(set(set(set(bank w)22 e)23 x)24 z)(Algebra.update 22 23 24).
Definition cap w i (x:term(dim w)):=less_equal x(bank w i).
Definition lifted {n}(b:nat->term n)i:=trename fsucc(b i).
Fixpoint direct {n}(b:nat->term n)p(rho:list(term n)) :formula n:=match p with
 |atom a i j=>pred b a(at_slot rho i)(at_slot rho j)
 |no a=>neg(direct b a rho)|arr a c=>implication(direct b a rho)(direct b c rho)
 |every a=>universal(implication(less_equal(variable fzero)(trename fsucc(b 0)))
                     (direct(lifted b)a(Rows.stack rho))) end.
Lemma direct_ren p {n m}(r:Fin n->Fin m)b v rho (frame:forall i,trename r(b i)=v i):
 frename r(direct b p rho)=direct v p(map(trename r)rho).
Proof.
 revert n m r b v rho frame;induction p;intros;cbn [direct frename neg].
 - destruct a;unfold pred;cbn [frename];rewrite ?Lookup.row_ren,!nth_map by reflexivity;now rewrite ?frame.
 - now rewrite IHp with (v:=v) by exact frame.
 - f_equal; [apply IHp1|apply IHp2];exact frame.
 - rewrite Cut.lift_rename,frame. f_equal;f_equal;rewrite <-Rows.stack_ren.
   apply IHp;intro i;unfold lifted;now rewrite Cut.lift_rename,frame.
Qed.
Lemma direct_sub p {n m}(f:Fin n->term m)b v rho (frame:forall i,tsubst f(b i)=v i):
 fsubst f(direct b p rho)=direct v p(map(tsubst f)rho).
Proof.
 revert n m f b v rho frame;induction p;intros;cbn [direct fsubst neg].
 - destruct a;unfold pred;cbn [fsubst];rewrite ?Lookup.row_sub,!nth_map by reflexivity;now rewrite ?frame.
 - now rewrite IHp with(v:=v) by exact frame.
 - f_equal; [apply IHp1|apply IHp2];exact frame.
 - rewrite lift_tm,frame. f_equal;f_equal;rewrite <-Rows.stack_sub.
   apply IHp;intro i;unfold lifted;now rewrite lift_tm,frame.
Qed.
Lemma all_at w p rho x (h:proves w(direct(bank w)(every p)rho)) (bx:proves w(cap w 0 x)):
 proves w(direct(bank w)p(x::rho)).
Proof.
 pose proof(universal_elim _ _ _ x h)as a;unfold instantiate in a;cbn [fsubst tsubst fin_match]in a.
 rewrite instance_shift_term in a. rewrite direct_sub with(v:=bank w) in a by
   (intro;apply instance_shift_term). rewrite Rows.unpack in a.
 exact(implication_elim _ _ _ _ a bx).
Qed.
Lemma cap_ren {w j} (f:move w j) i t: frename(ren f)(cap w i t)=cap j i(trename(ren f)t).
Proof. unfold cap;cbn [frename];now rewrite fields. Qed.
Lemma inc_ren {w j}(f:move w j) r e:frename(ren f)(inc w r e)=inc j(trename(ren f)r)(trename(ren f)e).
Proof. unfold inc;now rewrite Lookup.row_ren,!fields. Qed.
Lemma dig_ren {w j}(f:move w j) e i x:frename(ren f)(dig w e i x)=dig j(trename(ren f)e)(trename(ren f)i)(trename(ren f)x).
Proof. unfold dig;now rewrite Lookup.row_ren,!fields. Qed.
Lemma update_ren {w j}(f:move w j) e x z: frename(ren f)(update w e x z)=update j(trename(ren f)e)(trename(ren f)x)(trename(ren f)z).
Proof. apply Cut.template_ren;intro i;unfold set;destruct (Nat.eqb i 24),(Nat.eqb i 23),(Nat.eqb i 22);auto using fields. Qed.
Definition layout w (e:term(dim w))(rho:list(term(dim w))) :=
 forall i,i<length rho -> proves w(cap w 0(at_slot rho i)) /\ proves w(dig w e(numeral i)(at_slot rho i)).
Definition room w n := forall i,i<n->proves w(cap w 12(numeral i)).
Lemma room_move {w j}(f:move w j)n (ok:room w n):room j n.
Proof. intros i hi;pose proof(transport f _ (ok i hi))as q;now rewrite cap_ren,rename_numeral in q. Qed.
Lemma layout_move {w j}(f:move w j)e rho (ok:layout w e rho):
 layout j(trename(ren f)e)(map(trename(ren f))rho).
Proof. intros i hi;rewrite length_map in hi;destruct(ok i hi)as [a b].
 pose proof(transport f _ a)as a';pose proof(transport f _ b)as b'.
 rewrite cap_ren,nth_map in a' by reflexivity.
 rewrite dig_ren,rename_numeral,nth_map in b' by reflexivity;auto.
Qed.

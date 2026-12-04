(** Two evaluations can choose different fresh names and different
    representatives of their input variables. The connecting witnesses are
    actual finite paths in the same hierarchy graph. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Syntax Theories.
From TableHierarchy Require Language.
From ModelQuery Require Import World Syntax.
From HSepAdapter Require Named Graph Trace Spine.
Import FirstOrder FunctionalSyntax.
Module H:=Hw.Syntax.
Module L:=TableHierarchy.Language.
Record site w := Site {
 store:nat->term(dim w); next:nat; names:nat->nat;
 frame:Named.fields w store; fresh:forall i,names i<next;
 fit:forall i,proves w(cap w 0(store(Named.reg(names i))))
}.
Arguments store {w} _ _.
Arguments next {w} _.
Arguments names {w} _ _.
Arguments frame {w} _.
Arguments fresh {w} _ _.
Arguments fit {w} _ _.
Definition value {w}(s:site w)i:=store s(Named.reg(names s i)).
Definition read {w}(s:site w)p:=Named.atom (store s)(L.interpret p(next s)(names s)).
Definition moved {w j}(f:move w j)(s:site w) :site j :=
 Site j (Named.moved f(store s))(next s)(names s) (Named.fields_move f _ (frame s))
 (fresh s) (fun i=>Graph.cap_move f _ (fit s i)).
Lemma read_move {w j}(f:move w j)s p:frename(ren f)(read s p)=read(moved f s)p.
Proof. apply Named.atom_move. Qed.
Definition bind {w}(s:site w)x (ok:proves w(cap w 0 x)) :site w.
Proof.
 refine(Site w(Named.setname(store s)(next s)x)(S(next s))(L.push(next s)(names s))
 (Named.fields_set _ _ _ _ (frame s)) _ _).
 - intros [|i];cbn [L.push];[lia|pose proof(fresh s i);lia].
 - intros [|i];cbn [L.push];[now rewrite Named.at_hit|rewrite Named.at_other;[apply fit|pose proof(fresh s i);lia]].
Defined.
Lemma head {w}(s:site w)x ok:value(bind s x ok)0=x.
Proof. apply Named.at_hit. Qed.
Lemma tail {w}(s:site w)x ok i:value(bind s x ok)(S i)=value s i.
Proof. apply Named.at_other;change(next s<>names s i);pose proof(fresh s i);lia. Qed.
Definition connects {w}(s t:site w)(sigma:nat->H.term) := forall i,exists m j,
 sigma i=Spine.term m j /\ Trace.path w m (value t j)(value s i).
Lemma connects_move {w j}(f:move w j)s t sigma (c:connects s t sigma):
 connects(moved f s)(moved f t)sigma.
Proof. intro i;destruct(c i)as[m[k[eq path]]];exists m,k;split;[exact eq|exact(Trace.move m w j f _ _ path)]. Qed.
Lemma shift m j:H.ren_term S(Spine.term m j)=Spine.term m(S j).
Proof. induction m;[reflexivity|]. change(H.Fn1 0(H.ren_term S(Spine.term m j))=H.Fn1 0(Spine.term m(S j)));now rewrite IHm. Qed.
Lemma connects_bind {w}(s t:site w)sigma x ok (c:connects s t sigma):
 connects(bind s x ok)(bind t x ok)(H.up_subst sigma).
Proof. intros [|i].
 - exists 0,0;split;[reflexivity|cbn [Trace.path];now rewrite !head].
 - destruct(c i)as[m[j[eq path]]];exists m,(S j);split.
   + cbn [H.up_subst];now rewrite eq,shift.
   + now rewrite !tail.
Qed.
Lemma compose m : forall n w a b c,Trace.path w m a b ->Trace.path w n b c->Trace.path w (m+n) a c.
Proof.
 induction m;intros n w a b c p q;cbn [Trace.path Nat.add] in *;[congruence|].
 destruct p as [y[small[edge tail]]];exists y;repeat split;auto;eapply IHm;eassumption.
Qed.
Lemma term_sub m i sigma k j (eq:sigma i=Spine.term k j):
 H.subst_term sigma(Spine.term m i)=Spine.term(k+m)j.
Proof.
 induction m;cbn [Spine.term Theories.vh H.subst_term];[now rewrite Nat.add_0_r|].
 rewrite Nat.add_succ_r;cbn [Spine.term Theories.vh];now rewrite IHm.
Qed.
Print Assumptions connects_bind.

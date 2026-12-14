From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMInput RAMLayout RAMPlacement RAMFileLayout RAMFrameLanes Paths ClosedTarget CompactMachine CompactScope CompactRecords MarkedCursor RecordRequests RecordContents.
From PTSrk.ExplicitPTS.research Require RadixArgumentLayout.
Import ListNotations.
Set Implicit Arguments.
Lemma decode_legal c:RadixArgumentLayout.legal c->prepends(term_item c).
Proof. induction c;cbn[RadixArgumentLayout.legal];intro H;unfold prepends;intro tail;cbn[item_node proof_node spell fold_right].
 all:try solve[destruct name;try contradiction;cbn[proof_node spell fold_right];destruct(fold_right _ _ tail);reflexivity].
 all:try solve[destruct(fold_right _ _ tail);reflexivity].
 all:repeat match goal with IH:RadixArgumentLayout.legal _->prepends(term_item _)|-_=>specialize(IH ltac:(tauto));unfold prepends,item_node in IH end;
 repeat first[rewrite IHc1|rewrite IHc2|rewrite IHc|match goal with |-context[spell(CompactRecords.raw_node ?t)_]=>rewrite(read_raw t)end|match goal with |-context[spell(trail_node ?t)_]=>rewrite(read_trail t)end];destruct(fold_right _ _ tail);reflexivity. Qed.
Lemma unique xs p a b:RadixArgumentLayout.legal a->RadixArgumentLayout.legal b->placed xs p(proof_node a)->placed xs p(proof_node b)->a=b.
Proof. intros A B X Y;pose proof(@item_at xs p(term_item a)X(decode_legal _ A))as I;pose proof(@item_at xs p(term_item b)Y(decode_legal _ B))as J;congruence. Qed.
Definition region xs p x ls:=forall q c,p<=q<p+nodes x->RadixArgumentLayout.legal c->placed xs q(proof_node c)->In(q,c)ls.
Fixpoint fields xs p ys ls:=match ys with []=>True|y::rest=>region xs p y ls/\fields xs(p+nodes y)rest ls end.
Definition extent ys:=fold_right(fun x n=>nodes x+n)0 ys.
Lemma area x:nodes x=S(extent(children_of x)). Proof. destruct x;cbn[nodes extent children_of fold_right];lia. Qed.
Lemma in_fields xs ys:forall p ls,fields xs p ys ls->forall q c,p<=q<p+extent ys->RadixArgumentLayout.legal c->placed xs q(proof_node c)->In(q,c)ls.
Proof. induction ys as[|y ys IH];intros p ls F q c Range Ok X;cbn[extent fold_right]in Range;[lia|];destruct F as[One Rest];destruct(Nat.lt_ge_cases q(p+nodes y));[apply One;auto;lia|eapply IH;[exact Rest|unfold extent;lia|exact Ok|exact X]]. Qed.
Lemma cover xs p x ls:(forall c,RadixArgumentLayout.legal c->placed xs p(proof_node c)->In(p,c)ls)->fields xs(S p)(children_of x)ls->region xs p x ls.
Proof. intros Root Kids q c Range Ok X;destruct(Nat.eq_dec p q)as[<-|N];[eapply Root;eassumption|];eapply in_fields;[exact Kids|rewrite area in Range;lia|exact Ok|exact X]. Qed.
Lemma no_root xs p x ls:typeof x<>Framing.term->placed xs p x->forall c,RadixArgumentLayout.legal c->placed xs p(proof_node c)->In(p,c)ls.
Proof. intros Tag X c _ Y;exfalso;apply Tag;unfold typeof;rewrite <-(proj1(proof_form c));unfold typeof;pose proof(known_tag _ _ _ X);pose proof(known_tag _ _ _ Y);assert(top x=top(proof_node c))by congruence;congruence. Qed.
Lemma subregion xs p x a b:region xs p x a->incl a b->region xs p x b.
Proof. intros K Sub q c Range Legal X;apply Sub;now apply K. Qed.
Local Ltac split_fields P:=pose proof(children_placed _ _ _ P) as H; cbn[proof_node library_node CompactRecords.raw_node trail_node arrows_node children_of situated]in H;repeat match type of H with _ /\ _=>let F:=fresh in destruct H as[F H]end.
Lemma raw xs t:forall p,placed xs p(CompactRecords.raw_node t)->region xs p(CompactRecords.raw_node t)[].
Proof. induction t;intros p X;apply cover;try(eapply no_root;[|exact X];rewrite(proj1(raw_form _));discriminate);try exact I;
 cbn[CompactRecords.raw_node children_of fields];split_fields X;split;[apply IHt1;assumption|split;[apply IHt2;assumption|exact I]]. Qed.
Lemma arrows xs ts:forall p,placed xs p(arrows_node ts)->region xs p(arrows_node ts)[].
Proof. induction ts as[|[k t]ts IH];intros p X;apply cover;try(eapply no_root;[|exact X];rewrite(proj1(arrows_form _));discriminate);try exact I;
 cbn[arrows_node children_of fields];split_fields X;split;[apply raw;assumption|split;[apply IH;assumption|exact I]]. Qed.
Lemma trail xs t p:placed xs p(trail_node t)->region xs p(trail_node t)[].
Proof. intro X;apply cover;[eapply no_root;[|exact X];rewrite(proj1(trail_form _));discriminate|];cbn[trail_node children_of fields];split_fields X;split;[apply raw;assumption|split;[apply arrows;assumption|exact I]]. Qed.
Lemma code xs c:RadixArgumentLayout.legal c->forall p,placed xs p(proof_node c)->region xs p(proof_node c)(RadixArgumentLayout.labels c p).
Proof. induction c;intros Legal p X;apply cover.
 all:try solve[intros v V Y;pose proof(@unique _ _ _ _ V Legal Y X)as ->;cbn[RadixArgumentLayout.labels];now left].
 all:try solve[destruct name;exact I|exact I].
 all:cbn[RadixArgumentLayout.legal]in Legal;cbn[proof_node children_of fields];split_fields X;cbn[RadixArgumentLayout.labels RadixArgumentLayout.proof_left RadixArgumentLayout.proof_right RadixArgumentLayout.raw_size RadixArgumentLayout.proof_size];repeat split.
 all:eapply subregion;[first[apply IHc1;[tauto|assumption]|apply IHc2;[tauto|assumption]|apply IHc;[tauto|assumption]|apply raw;assumption|apply trail;assumption]|];
 unfold incl;intros v Inc;cbn[In]in Inc|-*;try rewrite in_app_iff;tauto. Qed.
Lemma file xs f:RadixArgumentLayout.legal_file f->forall p,placed xs p(library_node f)->region xs p(library_node f)(RadixArgumentLayout.records f p).
Proof. induction f as[|f IH c t];intros Legal p X;apply cover;try(eapply no_root;[|exact X];rewrite(proj1(file_form _));discriminate);try exact I;
 cbn[library_node children_of fields];split_fields X;cbn[RadixArgumentLayout.records RadixArgumentLayout.lib_size];destruct Legal as[C Old];repeat split.
 all:eapply subregion;[first[apply IH;assumption|apply code;assumption|apply raw;assumption]|];unfold incl;intros v Inc;apply in_or_app;first[left;assumption|right;assumption|contradiction]. Qed.
Theorem placed_proof xs f p c:xs=emit 0(library_node f)[]->RadixArgumentLayout.legal_file f->RadixArgumentLayout.legal c->placed xs p(proof_node c)->In(p,c)(RadixArgumentLayout.records f 0).
Proof. intros Eq Legal C X;eapply (@file xs f Legal 0);[rewrite Eq;now exists []| |exact C|exact X];pose proof(located_size _ _ _ X)as Lim;rewrite Eq,emitted_size in Lim;pose proof(nonempty_size(proof_node c));cbn[length]in Lim;lia. Qed.
Print Assumptions placed_proof.

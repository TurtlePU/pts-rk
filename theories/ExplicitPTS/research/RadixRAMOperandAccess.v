From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMInput RAMLayout RAMPlacement RAMFileLayout RAMFrameLanes RAMParents RAMAncestors RAMDeclarations CompactScope CompactRecords CompactMachine ClosedTarget RecordRequests RecordDecision FileBindings HeadInputs RecordContents.
From PTSrk.ExplicitPTS.research Require RadixRAMProofAddresses RadixOrdinaryLookup RadixOrdinaryForest RadixOperandForest RadixArgumentLayout RadixRAMSource.
Set Implicit Arguments.
Definition base xs f t a:=match a with known_rank _=>True|raw_at p=>RadixOrdinaryLookup.operand xs f t p(ordinary(contents_at xs)p)|erased_at p=>RadixOrdinaryLookup.operand xs f t p(erased(contents_at xs)p)end.
Definition view_fields xs f t v:=match v with literal(single a)|weakened _ a=>base xs f t a|literal(virtual_product a b)|applied a b=>base xs f t a/\base xs f t b|_=>True end.
Lemma raw_field xs f t p v:xs=emit 0(library_node f)nil->RadixOperandForest.logical t=library_node f->placed xs p(CompactRecords.raw_node v)->base xs f t(raw_at p).
Proof. intros Eq Tree P;unfold base;rewrite(proj1(contents_laws xs)p v P);apply RadixOrdinaryLookup.Raw;[|exact P];pose proof(located_size _ _ _ P)as Limit;rewrite Eq,emitted_size in Limit;unfold RadixOrdinaryForest.count;pose proof(f_equal nodes Tree)as N;pose proof(nonempty_size(CompactRecords.raw_node v));cbn[length]in Limit;lia. Qed.
Lemma erased_field xs f t p c g h:xs=emit 0(library_node f)nil->RadixArgumentLayout.legal_file f->placed xs p(proof_node c)->scoped_code g h c=true->base xs f t(erased_at p).
Proof. intros Eq File X Scope;unfold base;rewrite(proj1(proj2(contents_laws xs))_ _ X ltac:(now exists g,h));apply RadixOrdinaryLookup.Erased;eapply RadixRAMProofAddresses.placed_proof;[exact Eq|exact File|eapply RadixArgumentLayout.scoped_legal;exact Scope|exact X]. Qed.
Theorem source_fields xs f t D g G c p env L:xs=emit 0(library_node f)nil->RadixOperandForest.logical t=library_node f->RadixArgumentLayout.legal_file f->holds_global xs D g G->local_type D p=local_pointer xs p->slots xs p env->sources xs env L->placed xs p(proof_node c)->scoped_code g(length env)c=true->view_fields xs f t(source xs D p).
Proof. intros Eq T LegalFile Glob Loc Sl Heads X Scope;pose proof(known_tag _ _ _ X)as Tag;assert(Inp:p<length xs)by(pose proof(located_size _ _ _ X);pose proof(nonempty_size(proof_node c));lia).
 assert(At:forall i y,nth_error(children_of(proof_node c))i=Some y->placed xs(child xs p i)y)by(intros;eapply located_child;eassumption).
 unfold source;rewrite Tag;destruct c;cbn[proof_node top]in Tag|-*.
 - destruct name;cbn[scoped_code scoped_name]in Scope;try discriminate;cbn[top];try rewrite <-(slot_depth _ _ _ Sl),Scope.
   + eapply raw_field;[exact Eq|exact T|eapply Glob;now apply Nat.ltb_lt].
   + rewrite Loc;unfold local_pointer;cbn[proof_node top]in Tag;rewrite(@RadixRAMSource.local_payload xs p k Tag);destruct(nth_error env k)as[z|]eqn:N;[|apply nth_error_None in N;apply Nat.ltb_lt in Scope;lia].
     rewrite(proj1(lookup_slot _ _ _ _ _ Sl N Inp));destruct(Heads k z N)as(d&g0&h0&Y&S0&_);exact(@erased_field xs f t (S z)d g0 h0 Eq LegalFile Y S0).
 - exact I.
 - exact I.
 - cbn[scoped_code]in Scope;repeat rewrite andb_true_iff in Scope;split;[eapply (@erased_field _ _ _ _ c1 g(length env));[exact Eq|exact LegalFile|apply At;reflexivity|tauto]|eapply raw_field;[exact Eq|exact T|apply At;reflexivity]].
 - cbn[scoped_code]in Scope;repeat rewrite andb_true_iff in Scope;split;[eapply raw_field;[exact Eq|exact T|apply At;reflexivity]|eapply (@erased_field _ _ _ _ c2 g(length env));[exact Eq|exact LegalFile|apply At;reflexivity|tauto]].
 - cbn[scoped_code]in Scope;repeat rewrite andb_true_iff in Scope;eapply (@erased_field _ _ _ _ c2 g(length env));[exact Eq|exact LegalFile|apply At;reflexivity|tauto].
 - cbn[scoped_code]in Scope;apply andb_true_iff in Scope as[Id Ac];apply Nat.ltb_lt in Id;pose proof(Glob id Id)as Statement;rewrite(ordinary_pi _ _ _ Statement);destruct(G id)as[r|j|k|[]l r];try exact I.
   split;[eapply raw_field;[exact Eq|exact T|eapply located_child;[exact Statement|reflexivity]]|eapply (@erased_field _ _ _ _ c g(length env));[exact Eq|exact LegalFile|apply At;reflexivity|exact Ac]]. Qed.
Print Assumptions source_fields.

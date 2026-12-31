From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMInput RAMLayout RAMPlacement RAMFileLayout RAMCode RAMScopeFields
 ClosedTarget MarkedCursor CompactMachine CompactScope CompactRecords TreeEncoding TreeOffsets.
Import ListNotations.

(** Syntactic inversion for the entire tree grammar, before any scope or
    typing checks. Global symbols and file-use instructions are decoded at
    this point, so their later rejection is a property of the checker. *)
Inductive datum:=Raw (t:tree)|ProofTerm (c:CompactMachine.code)|Trail (p:prepared_path)|Steps (l:list (nat*tree))
 |Ctx (d:decls)|Claim (q:query)|File (f:CompactMachine.library).
Definition kind_of d:=match d with Raw _=>Framing.raw|ProofTerm _=>term|Trail _=>trail|Steps _=>arrows
 |Ctx _=>ctx|Claim _=>claim|File _=>Framing.library end.
Definition syntax d:=match d with Raw t=>raw_node t|ProofTerm c=>proof_node c|Trail p=>trail_node p|Steps l=>arrows_node l
 |Ctx d=>original_context d|Claim q=>original q|File f=>library_node f end.
Fixpoint lexical_context d:=match d with vacant=>True|add rest c=>lexical_context rest /\lexical_code c end.
Definition lexical d:=match d with ProofTerm c=>lexical_code c|Ctx d=>lexical_context d
 |Claim q=>lexical_context (declarations q) /\lexical_code (RAMCode.proof q)|File f=>lexical_file f|_=>True end.
Definition assemble t fs :option datum:=match t,fs with
 |rSort r,[]=>Some (Raw (rank r))|rVar k,[]=>Some (Raw (index k))|rGlobal k,[]=>Some (Raw (symbol k))
 |rPi,[Raw u;Raw v]=>Some (Raw (ClosedTarget.node prod_tag u v))
 |rLam,[Raw u;Raw v]=>Some (Raw (ClosedTarget.node lam_tag u v))
 |rApp,[Raw u;Raw v]=>Some (Raw (ClosedTarget.node app_tag u v))
 |eSort r,[]=>Some (ProofTerm (sort_code r))|eVar k,[]=>Some (ProofTerm (occurrence (index k)))
 |eGlobal k,[]=>Some (ProofTerm (occurrence (symbol k)))|eUse j,[ProofTerm c]=>Some (ProofTerm (use_code j c))
 |ePi,[ProofTerm u;ProofTerm v]=>Some (ProofTerm (product_code u v))
 |eLam,[ProofTerm u;Raw t;ProofTerm v]=>Some (ProofTerm (lambda_code u t v))
 |eApp,[Raw A;Raw B;ProofTerm u;ProofTerm v]=>Some (ProofTerm (application_code A B u v))
 |eCast,[ProofTerm u;ProofTerm v;Trail a;Trail b]=>Some (ProofTerm (cast_code u v a b))
 |Framing.path,[Raw u;Steps l]=>Some (Trail (u,l))|done,[]=>Some (Steps [])|step k,[Raw u;Steps l]=>Some (Steps ((k,u)::l))
 |cEmpty,[]=>Some (Ctx vacant)|cExtend,[Ctx d;ProofTerm c]=>Some (Ctx (add d c))
 |Framing.judgment,[Ctx d;ProofTerm c;Raw t]=>Some (Claim (request (length (forward d)) d c t))
 |emptyFile,[]=>Some (File empty_lib)|entry,[File f;ProofTerm c;Raw t]=>Some (File (next_entry f c t))
 |_,_=>None end.
Definition spells fs tail:=fold_right (fun v=>spell (syntax v)) tail fs.
Lemma build t fs : map kind_of fs=snd (layout t)->Forall lexical fs->exists v,
 assemble t fs=Some v /\kind_of v=fst (layout t) /\lexical v /\forall tail,spell (syntax v) tail=Some t::spells fs tail.
Proof.
 destruct t;cbn [layout fst snd];intro H.
 all: repeat match type of H with
 |map _ ?xs=_::_=>destruct xs as [|w rest];cbn [map] in H;[discriminate|injection H as A H;destruct w;cbn [kind_of] in A;try discriminate;clear A]
 |map _ ?xs=[]=>destruct xs;cbn [map] in H;[clear H|discriminate] end.
 all: intro L;repeat match goal with W:Forall _ (_::_) |- _=>inversion W;subst;clear W end.
 all: cbn [assemble];eexists;split;[reflexivity|];split;[reflexivity|];split;[cbn [lexical lexical_context lexical_code lexical_file declarations RAMCode.proof] in *;tauto|reflexivity].
Qed.
Lemma shaped_context d:typeof (original_context d)=ctx /\shape (original_context d).
Proof. induction d;cbn [original_context typeof top layout shape snd fst];auto;pose proof (proof_form a);intuition congruence. Qed.
Lemma shaped q:typeof (original q)=claim /\shape (original q).
Proof. destruct q as [h d c t];unfold original;cbn [declarations RAMCode.proof target shape typeof top layout fst snd];
 pose proof (shaped_context d);pose proof (proof_form c);pose proof (raw_form t);intuition congruence. Qed.
Lemma parsed:
 (forall k p xs stop tl,parses k p xs stop tl->exists d,kind_of d=k /\lexical d /\map Framing.code xs=spell (syntax d) (map Framing.code tl)) /\
 (forall ks p xs stop tl,parse_children ks p xs stop tl->exists ds,map kind_of ds=ks /\Forall lexical ds /\map Framing.code xs=spells ds (map Framing.code tl)).
Proof.
 apply parse_ind.
 - intros k p t stop xs ys E C [ds [K [L S]]];destruct (build t ds K L) as [v [_ [J [V B]]]].
   exists v;split;[congruence|];split;auto;cbn [map Framing.code];now rewrite B,S.
 - intros;exists [];split;[reflexivity|split;[constructor|reflexivity]].
 - intros k ks p xs mid tl stop rest A [v [K [L S]]] B [vs [J [R T]]];exists (v::vs);split;
    [cbn [map];now rewrite K,J|split;[now constructor|cbn [spells fold_right];rewrite S,T;reflexivity]].
Qed.
Theorem framed_claim xs:framed claim xs=true->exists q,lexical (Claim q) /\xs=emit 0 (original q) [].
Proof.
 intro F;apply framing_exact in F as [stop P];destruct (proj1 parsed _ _ _ _ _ P) as [v [K [L S]]].
 destruct v;cbn [kind_of] in K;try discriminate;exists q;split;auto;apply canonical_input;[apply (proj2 (shaped q))|rewrite (proj1 (shaped q));apply framing_exact;eauto|exact S].
Qed.

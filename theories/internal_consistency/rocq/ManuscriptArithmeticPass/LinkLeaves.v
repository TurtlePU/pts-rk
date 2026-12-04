(** Physical link constructors, including the two scoped outputs obtained
    by raw substitution in a separately funded original model. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticLogicalDeductions ArithmeticEquality ArithmeticOrderDeductions
 ArithmeticTermTowerBounds ArithmeticBinaryConstructors ArithmeticScopeConstructors ArithmeticDiscreteOrder
 ArithmeticSuccessorDeductions ArithmeticCallBounds ArithmeticSubstitutionScope ArithmeticSourceModelWitnesses ArithmeticBoundedQuantifierBlocks
 ArithmeticGroundClauseConstruction ArithmeticCheckerRules ArithmeticCallSyntax ArithmeticClauseFormula ArithmeticQuantifierBlocks.
From ManuscriptArithmeticPass Require Import DegreeProgram PassRows RawViews Workspace Packets Layers BetaRows.
From ManuscriptArithmeticDecoration Require SubjectTags.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term.
Definition regs xs i:=nth i xs Zero.
Fixpoint limits G B (xs:list term) : Type := match xs with []=>unit|x::tl=>(derives G(Le x B)*limits G B tl)%type end.
Lemma bounded_regs G B xs:limits G B xs->small G (regs xs) B.
Proof. induction xs;intros P [|i];first [exact (fst P)|apply IHxs,(snd P)|apply zero]. Qed.
Definition big_regs G p xs (D:layer G p)(L:limits G (p 4) xs):small G (regs xs) (p 6) :=
 fun i=>transitive _ _ _ _ (bounded_regs _ _ _ L i) (prev_sub _ _ D).
Definition save_scope G p q n x y (D:layer G p)
 (P:derives G(sc (p 4)(p 5)n x))(Q:derives G(sc (p 4)(p 5)(ArithmeticBinaryConstructors.next q n) y)):
 derives G(sc (p 8)(p 9)n (binary (ArithmeticBinaryConstructors.tag q) x y)).
Proof.
 eapply ArithmeticScopeConstructors.node;[apply destination,D|exact (retain _ _ D _ _ P)|exact(retain _ _ D _ _ Q)|].
 eapply transitive;[|exact (cost_room D)].
 destruct q; [apply (scope_price G (p 6) n pi x y)|apply (scope_price G (p 6) n lambda x y)|apply (scope_price G (p 6) n app x y)].
 all: eapply transitive;[|exact(prev_sub _ _ D)];
 first [exact (field _ _ _ _ _ 0 P)|exact (field _ _ _ _ _ 1 P)|exact (field _ _ _ _ _ 1 Q)].
Qed.
Definition link_packet p n d s h u v := packet (p 0)(p 1)(p 8)(p 9)n Children [d;s;h;u;v].
Lemma link_packet_ren p n d s h u v f : rename_formula f (link_packet p n d s h u v)=
 link_packet (move f p)(rn f n)(rn f d)(rn f s)(rn f h)(rn f u)(rn f v).
Proof. unfold link_packet;rewrite packet_ren;reflexivity. Qed.
Definition keep G p n d s h u v k a (D:layer G p)(K:operation k=Children)(ok:valid k)
 (E:project a k=stay d s h u v)(A:small G a (p 6))
 (I:derives G(facts (p 1)(Succ (p 0))(inner k a)))
 (O:derives G(facts (p 3)(Succ (p 2))(DegreeProgram.original k a)))(C:derives G(condition k a))
 (S0:derives G(sc (p 4)(p 5)n s))(H0:derives G(sc (p 4)(p 5)n h))
 (U0:derives G(sc (p 4)(p 5)n u))(V0:derives G(sc (p 4)(p 5)n v)):
 derives G(link_packet p n d s h u v).
Proof.
 pose proof(build G _ _ _ _ _ k a ok (pass_model D) A
   (transitive _ _ _ _ (cost_room D)(dest_pass _ _ D)) I O C) as P;rewrite K,E in P.
 eapply pack;[exact P|exact (save_scope _ _ ArithmeticBinaryConstructors.AppNode _ _ _ D S0 U0)|
 exact (save_scope _ _ ArithmeticBinaryConstructors.AppNode _ _ _ D H0 V0)|apply zero].
Qed.
Lemma open_beta G W T u s v h Z (D:derives G(BetaRows.exists_outputs W T u s v h))
 (go:forall J f,ArithmeticSourceModelWitnesses.extends G J f->forall x y,
 derives J(BetaRows.raw (rn f W)(rn f T)(rn f u)(rn f s)x)->
 derives J(BetaRows.raw (rn f W)(rn f T)(rn f v)(rn f h)y)->derives J(rename_formula f Z)):
 derives G Z.
Proof. eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact D].
 eapply (go _ _ (ArithmeticSourceModelWitnesses.under_block 2 G W _) (Var 1)(Var 0));
 [eapply and_left,here|eapply and_right,here]. Qed.
Definition preserve_raw G p n u s x (D:layer G p)(P:derives G(sc (p 4)(p 5)n u))
 (Q:derives G(sc (p 4)(p 5)(Succ n)s))(X:derives G(BetaRows.raw (p 6)(p 7) u s x)):
 derives G(sc (p 8)(p 9)n x).
Proof.
 eapply ArithmeticSubstitutionScope.scope_substitute;
 [exact (scope_room D)|exact (substitution_model D)|exact(destination D)|apply zero|
 exact (carry _ _ _ _ _ _ _ (previous D)(substitution_model D)(prev_sub _ _ D) Q)|
 exact (retain _ _ D _ _ P)|exact X].
Qed.
Definition charge G p n d A s a b h u v i j r x y (D:layer G p)
 (B:limits G (p 6) [d;A;s;a;b;h;u;v;i;j;r])
 (numbers:derives G (facts (p 3)(Succ (p 2)) [(Natural,[a;i]);(Natural,[b;j]);(Maximum,[Succ i;j;r])]))
 (C:derives G(Eq r d))
 (U0:derives G(sc (p 4)(p 5)n u))(S0:derives G(sc (p 4)(p 5)(Succ n)s))
 (V0:derives G(sc (p 4)(p 5)n v))(H0:derives G(sc (p 4)(p 5)(Succ n)h))
 (X:derives G(BetaRows.raw (p 6)(p 7) u s x))(Y:derives G(BetaRows.raw (p 6)(p 7) v h y)):
 derives G(link_packet p n d (binary TLam A s) (binary TLam (SubjectTags.grades a b) h) u v).
Proof.
 pose (args:=regs [d;A;s;a;b;h;u;v;i;j;r;x;y]).
 assert (bound:small G args (p 6)).
 { apply bounded_regs;cbn [limits] in B|-*;repeat split;
   first [exact(field _ _ _ _ _ 3 X)|exact(field _ _ _ _ _ 3 Y)|
     repeat match type of B with (_*_)%type=>first [exact (fst B)|apply snd in B] end]. }
 assert (rows:derives G(facts (p 3)(Succ(p 2))(DegreeProgram.original (compare hit) args))).
 { apply and_intro;[exact (and_left _ _ _ numbers)|].
   apply and_intro;[exact (and_left _ _ _ (and_right _ _ _ numbers))|].
   apply and_intro;[exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ numbers)))|].
   apply and_intro;[exact(carry _ _ _ _ _ _ _ (substitution_model D)(raw_model D)(sub_raw _ _ D) X)|].
   apply and_intro;[exact(carry _ _ _ _ _ _ _ (substitution_model D)(raw_model D)(sub_raw _ _ D) Y)|apply eq_reflexivity]. }
 pose proof(build _ _ _ _ _ _ (compare hit) args ltac:(vm_compute;repeat first [left;reflexivity|right])
   (pass_model D) bound (transitive _ _ _ _ (cost_room D)(dest_pass _ _ D))
   (eq_reflexivity _ Zero) rows C) as F.
 eapply pack;[exact F|exact(preserve_raw _ _ _ _ _ _ D U0 S0 X)|exact(preserve_raw _ _ _ _ _ _ D V0 H0 Y)|].
 eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone,zero|
 eapply transitive;[exact(successor_room D)|exact(sub_dest _ _ D)]].
Qed.

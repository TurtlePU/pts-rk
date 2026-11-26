(** Add retained-lambda grade readings to the actual recursive pass.
    Every additional branch is derived from the ordinary structural frame.
    At beta comparison the two readings refer to the children returned
    by that application. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticRankedOccurrenceInduction ArithmeticUniformSweepWitness ArithmeticUniformSweepSite
 ArithmeticLiftedPassInvariant ArithmeticUniformSweepProvenance ArithmeticUniformSweepChildren ArithmeticLiftedPassRules
 ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedSubstitutionNodeData ArithmeticUniformSweepNodeFrame
 ArithmeticUniformSweepStructural ArithmeticUniformSweepBetaSource ArithmeticUniformSweepBeta ArithmeticUniformContractumSupply
 ArithmeticParallelPassViewSyntax ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction
 ArithmeticFusedOccurrenceCopySweepCode ArithmeticFusedOccurrenceCopySweepRows.
Module ArithmeticFusedOccurrenceCopySweep.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases
 ArithmeticUniformSweepSite.ArithmeticUniformSweepSite ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation one:=(Succ Zero).
Local Abbreviation test:=ArithmeticRankedOccurrenceInduction.test. Local Abbreviation tail:=ArithmeticLiftedPassInvariant.tail.
Local Abbreviation edge:=ArithmeticUniformSweepWitness.edge. Local Abbreviation origin:=ArithmeticUniformSweepWitness.origin.
Local Abbreviation transition:=ArithmeticUniformSweepWitness.transition. Local Abbreviation keeps:=ArithmeticFusedOccurrenceCopySweepCode.keeps.
Definition action A (p:fs) d n t l g h:=And (test A p d n t l g h)(Imp (Eq d one)(keeps (tail 3 p) n (p 0)(p 1)t l)).
Definition enrich A:=ArithmeticRankedOccurrenceInduction.Motive (action A)
 (fun p d n t l g h=>ltac:(apply bounded_and;[apply ArithmeticRankedOccurrenceInduction.test_bounded|apply bounded_imp;[apply bounded_eq|apply ArithmeticFusedOccurrenceCopySweepCode.keeps_bounded]]))
 (fun p q d n t l g h E=>ltac:(unfold action;f_equal;[apply ArithmeticRankedOccurrenceInduction.test_ext;exact E|f_equal;rewrite (E 0),(E 1);apply ArithmeticFusedOccurrenceCopySweepCode.keeps_ext;intro i;exact (E(3+i))]))
 (fun p d n t l g h f=>ltac:(unfold action;cbn [rename_formula];rewrite ArithmeticRankedOccurrenceInduction.test_rename,ArithmeticFusedOccurrenceCopySweepCode.keeps_ren;reflexivity))
 (fun p d n t l g h f=>ltac:(unfold action;cbn [subst_formula];rewrite ArithmeticRankedOccurrenceInduction.test_subst,ArithmeticFusedOccurrenceCopySweepCode.keeps_sub;reflexivity)).
Definition origin_in G A p n t l g h (O:derives G (origin A p n t l g h)):derives G (origin (enrich A) p n t l g h).
Proof. apply and_intro;[exact O|apply imp_intro;eapply ArithmeticLiftedPassInvariant.impossible;apply here]. Defined.
Definition permit G A p q (O:derives G (allowed A p q)):derives G (allowed (enrich A) p q).
Proof. apply and_intro;[exact O|apply imp_intro;eapply ArithmeticLiftedPassInvariant.next_impossible;apply symmetry,here]. Defined.
Definition edge_in G A p n t l g h u a b (O:derives G(edge A p n t l g h u a b))(E:derives G(keeps p n t l u a)):
 derives G(edge(enrich A)p n t l g h u a b).
Proof. apply and_intro;[exact O|apply imp_intro,under;exact E]. Defined.
Definition edge_out G A p n t l g h u a b (O:derives G(edge(enrich A)p n t l g h u a b)):derives G(keeps p n t l u a).
Proof. eapply imp_elim;[eapply and_right;exact O|apply eq_reflexivity]. Defined.
Definition move G A p n t l g h u a b (O:derives G(transition A p n t l g h u a b))(E:derives G(keeps p n t l u a)):
 derives G(transition(enrich A)p n t l g h u a b).
Proof. apply and_intro;[apply origin_in;eapply and_left;exact O|apply edge_in;[eapply and_right;exact O|exact E]]. Defined.
Definition decorated A:=ArithmeticLiftedPassInvariant.decorate (enrich A).
Local Abbreviation call:=ArithmeticUniformSweepProvenance.call.
Local Abbreviation call_edges:=ArithmeticUniformSweepProvenance.call_edges.
Local Abbreviation shape:=ArithmeticRankedSubstitutionNodeData.shape.
Local Abbreviation dest:=ArithmeticUniformSweepNodeFrame.dest. Local Abbreviation out:=ArithmeticUniformSweepNodeFrame.out.
Local Abbreviation details:=ArithmeticParallelPassViewSyntax.details. Local Abbreviation cert:=ArithmeticUniformContractumSupply.certified.
Local Abbreviation worker:=ArithmeticUniformSweepBetaSource.worker. Local Abbreviation align:=ArithmeticUniformSweepBetaSource.align.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Definition inputs G A p d old s r (V:derives G(call(decorated A)p d old s r)):
 derives G(And (keeps p (s 1)(s 2)(s 4)(binary TLam (r 2)(r 3))(r 4))
 (keeps p (s 1)(s 3)(s 5)(r 6)(r 7))).
Proof.
 apply and_intro;eapply edge_out;eapply and_left;do 2 eapply and_right;[eapply and_left;exact V|eapply and_right;exact V].
Qed.
(** The typing callbacks conclude only the base origin/edge judgments.
    They see the stronger child observations, including [inputs]. *)
Record typing A:=Typing {
 leaf:forall G p q d v s u,site G (decorated A) p q d (Leaf v) s u->derives G (edge A p (s 1) (source (Leaf v) s) (stamp (Leaf v) s) (grade (Leaf v) s) Zero (source (Leaf v) s) (stamp (Leaf v) s) Zero);
 descend:forall G p q d b v s u,site G (decorated A) p q d (shape b v) s u->derives G (ArithmeticUniformSweepChildren.origins A p (shape b v) s);
 retain:forall G p q d b v s u x y l r h j,site G (decorated A) p q d (shape b v) s u->
 derives G (details q (node (shape b v)) (s 1) (s 2) (s 3) u x y)->
 derives G (results (decorated A) p d (shape b v) s x y l r h j)->
 ArithmeticUniformSweepStructural.frame G p b v s d x y l r h j->
 derives G (transition A p (s 1) (source (shape b v) s) (stamp (shape b v) s) (grade (shape b v) s) (flag (shape b v)) (source (dest b v) (out b s d x y l r h j)) (stamp (dest b v) (out b s d x y l r h j)) (flag (dest b v)));
 compare:forall G p q d old s r P,site G (decorated A) p q d (Application old) s (r 9)->derives G (call_edges q old s r)->derives G (call (decorated A) p d old s r)->
 ArithmeticUniformSweepBetaSource.frame G p old s d r P->derives G (align s r);
 copy:forall G p q d old s r P,site G (decorated A) p q d (Application old) s (r 9)->derives G (call_edges q old s r)->derives G (call (decorated A) p d old s r)->
 ArithmeticUniformSweepBetaSource.frame G p old s d r P->derives G (align s r)->
 forall K f C l h,ext G K f->derives K (cert (ren f (worker p s r d)) C l h)->
 derives K (ArithmeticUniformSweepBeta.post (ren f p) (ren f s) (ren f r) (rn f d) l h)->
 derives K (transition A (ren f p) (rn f (s 1)) (source (Application old) (ren f s)) (stamp (Application old) (ren f s)) (rn f (s 10)) Zero (rn f (r 9)) l h)
}.
Theorem rules A (T:typing A):ArithmeticUniformSweepProvenance.rules (decorated A).
Proof.
 apply ArithmeticLiftedPassRules.rules;constructor.
 - intros G p q d v s u S;apply edge_in;[exact (leaf A T _ _ _ _ _ _ _ S)|apply ArithmeticFusedOccurrenceCopySweepRows.leaf].
 - intros G p q d b v s u S;pose proof (descend A T _ _ _ _ _ _ _ _ S) as O;apply and_intro;apply origin_in;[eapply and_left;exact O|eapply and_right;exact O].
 - intros G p q d b v s u x y l r h j S D V F;apply move;[exact (retain A T _ _ _ _ _ _ _ _ _ _ _ _ _ _ S D V F)|exact (ArithmeticFusedOccurrenceCopySweepRows.retain _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S F)].
 - exact (compare A T).
 - intros G p q d old s r P S D V F E K f C l h mv cp N;apply move;[exact (copy A T _ _ _ _ _ _ _ _ S D V F E K f C l h mv cp N)|apply ArithmeticFusedOccurrenceCopySweepRows.beta].
Qed.
End ArithmeticFusedOccurrenceCopySweep.
Print Assumptions ArithmeticFusedOccurrenceCopySweep.rules.
Print Assumptions ArithmeticFusedOccurrenceCopySweep.inputs.

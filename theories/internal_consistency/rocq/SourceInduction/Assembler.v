(** Allocate one fixed block per original inference on one supplied segment.
    A provider sees only the original local evidence, completed literal
    premises and its fixed numerical allowance. *)
From SourceInduction Require Export LiteralChildren.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticSourcePremiseInduction.ArithmeticSourcePremiseInduction ArithmeticSourceTreeInduction.ArithmeticSourceTreeInduction
 ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks.
Local Abbreviation rn := rename_term.
Local Abbreviation iter := ArithmeticTermTowerBounds.iterate.
Local Abbreviation digit := ArithmeticBoundedDigits.digitF.

Definition ticket n k P V R out cs js q :=
 And (Le V q) (And (Le (iter k q) out) (slots n P V R q cs js)).
Definition funded n k P V R M out cs js := ArithmeticBoundedQuantifierBlocks.exists_block 1 M
 (ticket n k P (up 1 V) (up 1 R) (up 1 out) (up 1 cs) (map (up 1) js) (Var 0)).
Lemma ticket_ren n k P V R out cs js q f : rename_formula f (ticket n k P V R out cs js q) =
 ticket n k P (rn f V) (rn f R) (rn f out) (rn f cs) (map (rn f) js) (rn f q).
Proof. unfold ticket; cbn [rename_formula]; rewrite ArithmeticTermTowerBounds.iterate_rename,slots_ren; reflexivity. Qed.
Lemma funded_ren n k P V R M out cs js f : rename_formula f (funded n k P V R M out cs js) =
 funded n k P (rn f V) (rn f R) (rn f M) (rn f out) (rn f cs) (map (rn f) js).
Proof. unfold funded; rewrite ArithmeticBoundedClauseSyntax.block_rename,ticket_ren,!ArithmeticBoundedClauseSyntax.up_rename,!map_map.
 replace (map _ js) with (map (fun t=>up 1 (rn f t)) js) by (apply map_ext; intro t; symmetry; apply ArithmeticBoundedClauseSyntax.up_rename).
 reflexivity. Qed.
Lemma book n k P G V R M out cs js q (cap:derives G (Le q M)) (paid:derives G (ticket n k P V R out cs js q)) :
 derives G (funded n k P V R M out cs js).
Proof.
 eapply (ArithmeticWitnessAssignments.witnesses _ 1 _ _ (fun _=>q)); [intros; exact cap|].
 unfold ticket; cbn [subst_formula]; rewrite ArithmeticTermTowerBounds.iterate_subst,slots_sub,!ArithmeticLocalAssignments.assign_up,map_map.
 replace (map _ js) with js by (rewrite <-map_id at 1; apply map_ext; intro s; symmetry; apply ArithmeticLocalAssignments.assign_up).
 exact paid.
Qed.

Lemma fund_list n k P G e c cs js p l L i out (arity:length js=n)
 (past:history k P G e c) (M:certificate G e) (A:derives G (frame e))
 (CC:derives G (Le cs c)) (C:derives G (children (e 0) (e 1) cs js))
 (B:derives G (binary_row (e 0) (e 1) cs p l)) (gap:derives G (Le (Succ l) L))
 (idx:derives G (Le (index k (e 6) L) i)) (endrow:derives G (Le i (e 2)))
 (D:derives G (digit (e 5) (e 4) i out)):
 derives G (funded n k P (e 0) (e 1) (e 3) out cs js).
Proof.
 pose (atrow:=index k (e 6) l).
 pose proof (transitive _ _ _ _ (block_room k _ (e 6) _ _ gap) idx) as room.
 assert (inside:derives G (Le atrow (e 2))).
 { eapply transitive; [|exact endrow]. eapply transitive; [|exact room].
   eapply right_equality; [apply symmetry,ArithmeticTowerFixedIteration.advance_add|apply ArithmeticAdditionCancellation.extend_right]. }
 eapply (with_digit _ _ _ _ _ atrow _ (and_left _ _ _ A) inside).
 intros J f q mv bound hit. rewrite funded_ren.
 pose proof (mv _ A) as AA; rewrite frame_ren in AA.
 moved mv inside inside'. moved mv endrow endrow'. moved mv D D'.
 moved mv room room'. unfold atrow in hit,inside'; rewrite index_ren in hit,inside'.
 moved mv B BB. moved mv C CT. moved mv CC CC'. moved mv M MM.
 apply (book _ _ _ _ _ _ _ _ _ _ q bound). apply and_intro.
 - eapply transitive; [exact (and_right _ _ _ (and_right _ _ _ AA))|].
   eapply (ArithmeticSourceWindowBudget.repeated 0); [exact (and_left _ _ _ AA)|apply ArithmeticAdditionCancellation.extend_right|exact inside'|exact (and_left _ _ _ (and_right _ _ _ AA))|exact hit].
 - apply and_intro.
   + eapply (ArithmeticSourceWindowBudget.repeated k); [exact (and_left _ _ _ AA)| |exact endrow'|exact hit|exact D'].
     rewrite ArithmeticTowerFixedIteration.advance_rename,index_ren in room'; exact room'.
   + eapply (collect n k P _ (acted f e) (rn f c)); [rewrite length_map; exact arity|eapply history_move; eassumption|exact MM|exact CC'|exact CT|exact BB|apply reflexive|exact inside'|exact bound|exact hit].
Qed.

Lemma fund_node k P G e c j r cs js p L i out
 (past:history k P G e c) (M:certificate G e) (A:derives G (frame e))
 (E:derives G (Eq (pair_term j (pair_term r cs)) c))
 (C:derives G (children (e 0) (e 1) cs js))
 (B:derives G (binary_row (e 0) (e 1) c p L))
 (idx:derives G (Le (index k (e 6) L) i)) (top:derives G (Le i (e 2))) (D:derives G (digit (e 5) (e 4) i out)):
 derives G (funded (length js) k P (e 0) (e 1) (e 3) out cs js).
Proof.
 assert (pairbin:derives G (binary_row (e 0) (e 1) (pair_term j (pair_term r cs)) p L)).
 { eapply ArithmeticFactTransport.transport; [|exact B]. split; [exact (symmetry _ _ _ E)|split; [apply eq_reflexivity|split; [apply eq_reflexivity|exact tt]]]. }
 pose proof (children_below _ _ _ _ _ E) as below.
 eapply (split_pair _ _ _ _ _ _ _ _ M pairbin); intros J f mv _ la pr lr _ br e1.
 rewrite ArithmeticCallSyntax.pair_rename in br. moved mv M MM. rewrite funded_ren.
 eapply (split_pair _ _ _ _ _ _ _ _ MM br); intros K g v _ lb ps ls _ bs e2. rewrite funded_ren.
 moved mv A A1. moved v A1 A2. moved v MM M2. moved mv C C1. moved v C1 C2.
 moved mv below cc1. moved v cc1 cc2. moved mv idx i1. moved v i1 i2.
 moved mv top h1. moved v h1 h2. moved mv D d1. moved v d1 d2.
 pose proof (v _ (right_gap _ _ _ _ e1)) as outer.
 eapply (fund_list _ k P _ (acted g (acted f e)) (rn g (rn f c)));
 [rewrite !length_map; reflexivity|apply (history_move _ _ _ _ _ _ _ v (history_move _ _ _ _ _ _ _ mv past))|
 exact M2|exact A2|exact cc2|exact C2|exact bs| |exact i2|exact h2|exact d2].
 eapply transitive; [exact (right_gap _ _ _ _ e2)|]. apply ArithmeticCallBounds.forget_successor; exact outer.
Qed.

From PTSrk.SelfConsistency Require Import ArithmeticHornProofs ArithmeticDomainSyntax.
Definition evidence cl (sh:layout cl) V R c cs :=
 And (model V R (Succ V)) (And (Eq (pair_term (judgment sh) (pair_term (rule_code sh) cs)) c)
 (And (fact R (Succ V) Tree [c;judgment sh]) (And (children V R cs (subgoals sh))
 (And (ArithmeticClauseInvariant.tests cl)
 (ArithmeticClauseInvariant.values (ArithmeticHornInstanceSyntax.predicate R (Succ V)) (ArithmeticHornProofs.premises cl)))))).
(** Local EA operation. Neither a tower, a binary length, an induction
    hypothesis nor an accepted output packet is supplied to a builder. *)
Definition builder k P cl (sh:layout cl) := forall G V R c cs f q out,
 derives G (rename_formula f (evidence cl sh V R c cs)) ->
 derives G (ticket (length (subgoals sh)) k P (rn f V) (rn f R) out (rn f cs) (map (rn f) (subgoals sh)) q) ->
 derives G (packet P out (rn f c) (rn f (judgment sh))).

Lemma ticket_comp n k P V R out cs js q f g :
 ticket n k P (rn g (rn f V)) (rn g (rn f R)) out (rn g (rn f cs)) (map (rn g) (map (rn f) js)) q =
 ticket n k P (rn (fun i=>g(f i)) V) (rn (fun i=>g(f i)) R) out (rn (fun i=>g(f i)) cs) (map (rn (fun i=>g(f i))) js) q.
Proof. rewrite !rename_term_comp,map_map; f_equal; apply map_ext; intro t; apply rename_term_comp. Qed.

Lemma dispatch k P cl sh (build:builder k P cl sh) : local_with_prior (template k P) ambient cl sh.
Proof.
 intros G e c cs A M E F C T V past _. unfold assumptions,ambient in A. rewrite frame_sub in A.
 assert (raw:derives G (evidence cl sh (e 0) (e 1) c cs)).
 { unfold evidence; repeat (apply and_intro; [assumption|]); exact V. }
 rewrite template_exact. apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 match goal with |- derives (?H::?B) _ => pose (mv:=under_block 4 G (ceiling e) H);
   pose (requestrow:=here B H) end.
 pose (f:=fun n=>4+n). pose (env:=acted f e).
 pose proof (history_move k P _ _ _ _ _ mv past) as hist.
 moved mv M MM. moved mv A AA. moved mv E EE. change (derives G (children (e 0) (e 1) cs (subgoals sh))) in C. moved mv C CC.
 pose proof (fund_node k P _ env (up 4 c) (up 4 (judgment sh)) (up 4 (rule_code sh)) (up 4 cs)
 (map (up 4) (subgoals sh)) (Var 3) (Var 2) (Var 1) (Var 0) hist MM AA EE CC
 (and_left _ _ _ requestrow) (and_left _ _ _ (and_right _ _ _ requestrow))
 (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ requestrow)))
 (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ requestrow)))) as paid.
 rewrite length_map in paid. eapply ArithmeticBoundedQuantifierBlocks.eliminate; [|exact paid].
 unfold raise; rewrite packet_ren. unfold up. rewrite !rename_term_comp.
 eapply (build _ (e 0) (e 1) c cs (fun n=>1+(4+n)) (Var 0)).
 - pose proof (mv _ raw) as first. match goal with |- derives (?U::?Ctx) _ => pose proof (under_block 1 _ (env 3) U _ first) as both end.
   unfold ArithmeticQuantifierBlocks.raise in both. rewrite ArithmeticDomainSyntax.rename_formula_comp in both. exact both.
 - rewrite <-(ticket_comp _ _ _ _ _ _ _ _ _ (fun n=>4+n) (fun n=>1+n)).
   match goal with |- derives (?H::?B) _ => pose proof (here B H) as given end.
   unfold env,acted,f in given. unfold up in given. rewrite (rename_term_comp cs (fun n=>1+n) (fun n=>4+n)). exact given.
Qed.

Fixpoint builders k P cs : layouts cs -> Type := match cs return layouts cs -> Type with
 | []=>fun _=>unit | cl::tail=>fun shapes=>(builder k P cl (fst shapes) * builders k P tail (snd shapes))%type end.
Definition compile_rules k P cs : forall shapes,builders k P cs shapes ->
 cases_with_prior (template k P) ambient cs shapes.
Proof. induction cs; intros shapes ops; [exact tt|split; [exact (dispatch _ _ _ _ (fst ops))|apply IHcs,(snd ops)]]. Defined.
Definition original_builders k P := builders k P ArithmeticCheckerRules.rules all_layouts.

Theorem assemble k P (BP:bounded P) (ops:original_builders k P) G e c j p l i out
 (M:certificate G e) (A:derives G (frame e)) (F:derives G (source e c j))
 (B:derives G (binary_row (e 0) (e 1) c p l))
 (I:derives G (Le (index k (e 6) l) i)) (H:derives G (Le i (e 2)))
 (O:derives G (Le out (e 3))) (D:derives G (digit (e 5) (e 4) i out)):
 derives G (packet P out c j).
Proof.
 eapply answer; [|exact B|exact I|exact H|exact O|exact D].
 rewrite <-template_exact. eapply tree_with_prior; [apply template_bounded,BP|apply compile_rules,ops| |exact M|exact F].
 unfold assumptions,ambient; rewrite frame_sub; exact A.
Qed.
Print Assumptions fund_node.
Print Assumptions dispatch.
Print Assumptions assemble.

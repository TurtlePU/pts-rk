(** Source scheduling at 814 levels per serialization bit. Each rule reads the literal child list at its own digit and receives a full 2442-level allowance. *)
From SourceInduction Require Import Assembler.
From ManuscriptFormationStages Require ChildList StagePrice.
From PTSrk.SelfConsistency Require Import ArithmeticDomainSyntax.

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

Lemma fund_list n P G e c cs js p l L i out (arity:length js=n)
 (past:history 814 P G e c) (M:certificate G e) (A:derives G (frame e))
 (CC:derives G (Le cs c)) (C:derives G (children (e 0) (e 1) cs js))
 (B:derives G (binary_row (e 0) (e 1) cs p l)) (gap:derives G (Le (Succ(Succ(Succ l))) L))
 (idx:derives G (Le (index 814 (e 6) L) i)) (endrow:derives G (Le i (e 2)))
 (D:derives G (digit (e 5) (e 4) i out)):
 derives G (funded n 2442 P (e 0) (e 1) (e 3) out cs js).
Proof.
 pose (atrow:=index 814 (e 6) l).
 pose(block:=fun p q (r:derives G(Le(Succ p)q))=>block_room 814 G(e 6)p q r).
 assert(room:derives G(Le(ArithmeticTowerFixedIteration.advance 2442 atrow)i)).
 { change(ArithmeticTowerFixedIteration.advance 2442 atrow)with(ArithmeticTowerFixedIteration.advance 814(ArithmeticTowerFixedIteration.advance 814(ArithmeticTowerFixedIteration.advance 814 atrow))).
   eapply transitive;[|exact idx]. eapply transitive;[|exact(block _ _ gap)].
   eapply transitive;[|apply StagePrice.advance_mono;exact(block _ _ (reflexive G(Succ(Succ l))))].
   do 2 apply StagePrice.advance_mono;exact(block _ _ (reflexive G(Succ l))). }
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
   + eapply (ArithmeticSourceWindowBudget.repeated 2442); [exact (and_left _ _ _ AA)| |exact endrow'|exact hit|exact D'].
     unfold atrow in room';rewrite ArithmeticTowerFixedIteration.advance_rename,index_ren in room'; exact room'.
   + eapply (collect n 814 P _ (acted f e) (rn f c)); [rewrite length_map; exact arity|eapply history_move; eassumption|exact MM|exact CC'|exact CT|exact BB|apply reflexive|exact inside'|exact bound|exact hit].
Qed.

Lemma fund_node P G e c j tag regs cs js p L i out
 (past:history 814 P G e c) (M:certificate G e) (A:derives G(frame e))
 (E:derives G(Eq(pair_term j(pair_term(pair_term tag regs)cs))c))
 (C:derives G(children(e 0)(e 1)cs js))(B:derives G(binary_row(e 0)(e 1)c p L))
 (idx:derives G(Le(index 814(e 6)L)i))(top:derives G(Le i(e 2)))(D:derives G(digit(e 5)(e 4)i out)):
 derives G(funded(length js)2442 P(e 0)(e 1)(e 3)out cs js).
Proof.
 assert(pairbin:derives G(binary_row(e 0)(e 1)(pair_term j(pair_term(pair_term tag regs)cs))p L)).
 { eapply ArithmeticFactTransport.transport;[|exact B]. split;[exact(symmetry _ _ _ E)|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]. }
 pose(below:=children_below _ _ _ _ _ E).
 eapply(ChildList.child_list G(e 0)(e 1)j tag regs cs p L _ M pairbin);intros J f mv0 b l bits gap.
 rewrite funded_ren. moved mv0 M MM. moved mv0 A AA. moved mv0 C CC. moved mv0 below cc'.
 moved mv0 idx idx'. moved mv0 top top'. moved mv0 D D'.
 eapply(fund_list (length js) P J(acted f e)(rn f c)(rn f cs)(map(rn f)js)b l(rn f L)(rn f i)(rn f out));
 [apply length_map|eapply history_move;[exact mv0|exact past]|exact MM|exact AA|exact cc'|exact CC|exact bits|exact gap|exact idx'|exact top'|exact D'].
Qed.
Lemma dispatch P cl sh tag regs (physical:rule_code sh=pair_term tag regs) (build:builder 2442 P cl sh) : local_with_prior (template 814 P) ambient cl sh.
Proof.
 intros G e c cs A M E F C T V past _. unfold assumptions,ambient in A. rewrite frame_sub in A.
 assert (raw:derives G (evidence cl sh (e 0) (e 1) c cs)).
 { unfold evidence; repeat (apply and_intro; [assumption|]); exact V. }
 rewrite template_exact. apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 match goal with |- derives (?H::?B) _ => pose (mv:=under_block 4 G (ceiling e) H);
   pose (requestrow:=here B H) end.
 pose (f:=fun n=>4+n). pose (env:=acted f e).
 pose proof (history_move 814 P _ _ _ _ _ mv past) as hist.
 moved mv M MM. moved mv A AA. moved mv E EE. change (derives G (children (e 0) (e 1) cs (subgoals sh))) in C. moved mv C CC.
 rewrite physical,ArithmeticCallSyntax.pair_rename in EE.
 pose proof (fund_node P _ env (up 4 c) (up 4 (judgment sh)) (up 4 tag)(up 4 regs) (up 4 cs)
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

Theorem rules P (ops:original_builders 2442 P):rule_cases_with_prior(template 814 P)ambient.
Proof.
 unfold original_builders,builders in ops; unfold rule_cases_with_prior;
 cbn [ArithmeticCheckerRules.rules all_layouts cases_with_prior] in ops|-*.
 repeat lazymatch goal with |-(_*_)%type=>split end;try exact tt.
 all:eapply dispatch;[reflexivity|];repeat match type of ops with (_*_)%type=>destruct ops as [? ops]end;assumption.
Qed.
Theorem assemble P (BP:bounded P) (ops:original_builders 2442 P) G e c j p l i out
 (M:certificate G e) (A:derives G (frame e)) (F:derives G (source e c j))
 (B:derives G (binary_row (e 0) (e 1) c p l))
 (I:derives G (Le (index 814 (e 6) l) i)) (H:derives G (Le i (e 2)))
 (O:derives G (Le out (e 3))) (D:derives G (digit (e 5) (e 4) i out)):
 derives G (packet P out c j).
Proof.
 eapply (answer 814); [|exact B|exact I|exact H|exact O|exact D].
 rewrite <-template_exact. eapply tree_with_prior; [apply template_bounded,BP|apply rules,ops| |exact M|exact F].
 unfold assumptions,ambient; rewrite frame_sub; exact A.
Qed.
Print Assumptions fund_node.
Print Assumptions assemble.

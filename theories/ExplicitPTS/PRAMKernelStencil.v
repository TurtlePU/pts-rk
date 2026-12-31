From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetVector PRAMProgram PRAMState PRAMScan PRAMExpressions PRAMColumns PRAMKernels PRAMMatrix
 PRAMProbeLevels PRAMSourceTape PRAMStencil PRAMCommandStencil PRAMFormStencil.
Import ListNotations.

Inductive family:=stop|column (width bank:scalar) (e:PRAMFormStencil.formula)|summed (width bank:scalar)
 |searched (q limit a b dest:scalar)|levels (q h:scalar)|together (l r:family).
Fixpoint denote f k:=match k with stop=>[]|column q p e=>[atrow (read f q) (read f p) (PRAMFormStencil.denote f e)]
 |summed n p=>[PRAMKernels.summed (read f n) (read f p)]|searched q n x y d=>[PRAMKernels.searched (read f q) (read f n) (read f x) (read f y) (read f d)]
 |levels q h=>PRAMProbeLevels.levels (read f q) (read f h)|together a b=>denote f a++denote f b end.
Definition zero_levels scratch q:=join (placed q (constant 236) (lit (constant 0)) scratch) (placed q (constant 237) (lit (constant 1)) scratch).
Definition step_levels scratch q h:=let pass:=bin Smaller (plain (cell 235)) (lit (power h)) in
 join (placed q (constant 236) (PRAMFormStencil.choose pass (plain (cell 236)) (lit h)) scratch)
      (placed q (constant 237) (PRAMFormStencil.choose pass (plain (cell 237)) (lit (power h))) scratch).
Definition generate_levels scratch q count:=loop count (zero_levels scratch q)
 (join (slot 0) (step_levels (up scratch) (up q) (succ (input 0)))).
Lemma command_list_app scratch xs ys:command_list scratch (xs++ys)=command_list scratch xs++command_list scratch ys.
Proof. apply flat_map_app. Qed.
Lemma steps_at scratch q h f v:build (step_levels scratch q h) f v=
 PRAMSourceTape.commands (command_list (read f scratch) (level_step (read f q) (read f h))).
Proof. unfold step_levels,level_step;cbn [command_list flat_map];rewrite app_nil_r;
 apply build_join;[apply (placed_at q (constant 236))|apply (placed_at q (constant 237))]. Qed.
Lemma levels_at scratch q h f v:build (generate_levels scratch q h) f v=
 PRAMSourceTape.commands (command_list (read f scratch) (PRAMProbeLevels.levels (read f q) (read f h))).
Proof. apply (build_loop _ _ _ _ _ (fun j=>PRAMSourceTape.commands (command_list (read f scratch) (PRAMProbeLevels.levels (read f q) j)))).
 - cbn [PRAMProbeLevels.levels command_list flat_map];rewrite app_nil_r;apply build_join;[apply (placed_at q (constant 236) (lit (constant 0)))|apply (placed_at q (constant 237) (lit (constant 1)))].
 - intro i;cbn [PRAMProbeLevels.levels];rewrite command_list_app;apply build_join;[reflexivity|].
   pose proof (steps_at (up scratch) (up q) (succ (input 0)) (i::f) (PRAMSourceTape.commands (command_list (read f scratch) (PRAMProbeLevels.levels (read f q) i))::v)) as S;
   rewrite !read_up in S;exact S.
Qed.
Fixpoint template scratch k:=match k with stop=>empty|column n p e=>placed n p e scratch
 |summed n p=>scan n p (depth n)|searched q n x y d=>one (bounds q n (succ (depth n)) x y d)
 |levels q h=>generate_levels scratch q h|together a b=>join (template scratch a) (template scratch b) end.
Theorem generated scratch k f v:build (template scratch k) f v=PRAMSourceTape.commands (command_list (read f scratch) (denote f k)).
Proof. induction k;cbn [template denote];[reflexivity| | | |apply levels_at|rewrite command_list_app;now apply build_join].
 - cbn [command_list flat_map];rewrite app_nil_r;apply placed_at.
 - cbn [command_list flat_map];rewrite app_nil_r;apply (scan_at width bank (depth width)).
 - apply build_one;apply (bounds_at q limit (succ (depth limit))).
Qed.

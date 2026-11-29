(module
  (type (;0;) (func (param i32) (result i32)))
  (type (;1;) (func (param i32 i32) (result i32)))
  (type (;2;) (func (param i32 i32 i32 i32) (result i32)))
  (type (;3;) (func))
  (type (;4;) (func (param i32)))
  (type (;5;) (func (result i32)))
  (func (;0;) (type 0) (param i32) (result i32)
    (local i32 i32 i32)
    global.get 0
    local.set 1
    local.get 1
    local.get 0
    i32.add
    local.set 2
    local.get 2
    local.get 1
    i32.lt_u
    if  ;; label = @1
      unreachable
    end
    local.get 2
    i32.const 1
    i32.sub
    i32.const 16
    i32.shr_u
    i32.const 1
    i32.add
    local.set 3
    local.get 3
    memory.size
    i32.gt_u
    if  ;; label = @1
      local.get 3
      memory.size
      i32.sub
      memory.grow
      i32.const -1
      i32.eq
      if  ;; label = @2
        unreachable
      end
    end
    local.get 2
    global.set 0
    local.get 1)
  (func (;1;) (type 1) (param i32 i32) (result i32)
    (local i32)
    i32.const 8
    call 0
    local.set 2
    local.get 2
    local.get 0
    i32.store
    local.get 2
    local.get 1
    i32.store offset=4
    local.get 2)
  (func (;2;) (type 2) (param i32 i32 i32 i32) (result i32)
    local.get 0
    local.get 1
    call 1
    local.get 2
    local.get 3
    call 1
    drop)
  (func (;3;) (type 0) (param i32) (result i32)
    (local i32)
    local.get 0
    i32.const 2
    i32.shl
    i32.load
    local.tee 1
    if  ;; label = @1
      local.get 1
      return
    end
    local.get 0)
  (func (;4;) (type 3)
    (local i32 i32 i32 i32 i32)
    i32.const 1024
    local.set 0
    block  ;; label = @1
      loop  ;; label = @2
        local.get 0
        i32.load8_u
        local.set 1
        local.get 1
        i32.eqz
        br_if 1 (;@1;)
        local.get 0
        i32.const 1
        i32.add
        local.set 0
        local.get 1
        i32.const 61
        i32.eq
        if  ;; label = @3
          local.get 0
          i32.load8_u
          i32.const 2
          i32.shl
          local.get 3
          i32.load
          i32.store
          local.get 0
          i32.const 1
          i32.add
          local.set 0
          local.get 3
          i32.load offset=4
          local.set 3
          br 1 (;@2;)
        end
        i32.const 0
        local.set 2
        local.get 1
        i32.const 64
        i32.eq
        if  ;; label = @3
          i32.const 2
          local.set 2
        end
        local.get 1
        i32.const 62
        i32.eq
        if  ;; label = @3
          i32.const 4
          local.set 2
        end
        local.get 1
        i32.const 43
        i32.eq
        if  ;; label = @3
          i32.const 5
          local.set 2
        end
        local.get 2
        if  ;; label = @3
          local.get 3
          i32.load offset=4
          local.set 4
          local.get 2
          local.get 4
          i32.load
          local.get 3
          i32.load
          i32.const 0
          call 2
          local.get 4
          i32.load offset=4
          call 1
          local.set 3
        else
          local.get 1
          call 3
          local.get 3
          call 1
          local.set 3
        end
        br 0 (;@2;)
      end
    end
    global.get 0
    global.set 1
    global.get 1
    global.set 3)
  (func (;5;) (type 2) (param i32 i32 i32 i32) (result i32)
    (local i32)
    local.get 1
    local.get 3
    i32.ne
    if  ;; label = @1
      i32.const 1
      i32.const -1
      local.get 1
      local.get 3
      i32.gt_u
      select
      return
    end
    loop  ;; label = @1
      local.get 1
      i32.eqz
      if  ;; label = @2
        i32.const 0
        return
      end
      local.get 0
      i32.load8_u
      local.get 2
      i32.load8_u
      i32.sub
      local.set 4
      local.get 4
      if  ;; label = @2
        local.get 4
        return
      end
      local.get 0
      i32.const 1
      i32.add
      local.set 0
      local.get 2
      i32.const 1
      i32.add
      local.set 2
      local.get 1
      i32.const 1
      i32.sub
      local.set 1
      br 0 (;@1;)
    end
    unreachable)
  (func (;6;) (type 1) (param i32 i32) (result i32)
    i32.const 0
    local.get 0
    local.get 1
    i32.const 0
    call 2)
  (func (;7;) (type 1) (param i32 i32) (result i32)
    (local i32 i32 i32 i32)
    local.get 0
    i32.load offset=4
    local.set 4
    local.get 0
    i32.load offset=8
    local.tee 2
    local.set 3
    block  ;; label = @1
      loop  ;; label = @2
        local.get 3
        i32.eqz
        br_if 1 (;@1;)
        local.get 3
        i32.const 1
        i32.sub
        local.set 3
        local.get 4
        local.get 3
        i32.add
        i32.load8_u
        i32.const 255
        i32.eq
        br_if 0 (;@2;)
        local.get 3
        i32.const 1
        i32.add
        local.set 3
      end
    end
    local.get 3
    i32.eqz
    if  ;; label = @1
      local.get 2
      i32.const 1
      i32.add
      local.set 2
    end
    local.get 2
    call 0
    local.set 5
    local.get 5
    i32.const 1
    local.get 2
    memory.fill
    local.get 3
    if  ;; label = @1
      local.get 5
      local.get 4
      local.get 3
      memory.copy
      local.get 5
      local.get 3
      i32.add
      i32.const 1
      i32.sub
      local.set 3
      local.get 3
      local.get 3
      i32.load8_u
      i32.const 1
      i32.add
      i32.store8
    end
    local.get 5
    local.get 2
    local.get 1
    i32.load offset=4
    local.get 1
    i32.load offset=8
    call 5
    i32.const 0
    i32.lt_s
    if  ;; label = @1
      local.get 1
      return
    end
    local.get 5
    local.get 2
    call 6)
  (func (;8;) (type 1) (param i32 i32) (result i32)
    (local i32)
    local.get 0
    i32.load offset=12
    local.set 2
    local.get 0
    i32.load offset=8
    local.get 2
    i32.load
    local.get 1
    local.get 2
    i32.const 0
    call 2
    call 10)
  (func (;9;) (type 1) (param i32 i32) (result i32)
    local.get 0
    i32.load
    i32.const 3
    i32.eq
    if  ;; label = @1
      local.get 0
      local.get 1
      call 8
      return
    end
    i32.const 2
    local.get 0
    local.get 1
    i32.const 0
    call 2)
  (func (;10;) (type 1) (param i32 i32) (result i32)
    (local i32 i32 i32)
    local.get 0
    i32.const 128
    i32.lt_u
    if  ;; label = @1
      local.get 0
      i32.const 52
      i32.le_u
      if  ;; label = @2
        loop  ;; label = @3
          local.get 0
          i32.const 48
          i32.eq
          if  ;; label = @4
            local.get 1
            i32.load offset=4
            return
          end
          local.get 1
          i32.load offset=8
          local.set 1
          local.get 0
          i32.const 1
          i32.sub
          local.set 0
          br 0 (;@3;)
        end
      end
      i32.const 0
      local.get 0
      i32.const 64
      i32.sub
      local.get 0
      i32.const 90
      i32.eq
      select
      local.set 2
      local.get 1
      i32.load
      local.get 2
      i32.const 2
      i32.shl
      i32.add
      i32.load
      return
    end
    local.get 0
    i32.load
    local.set 2
    local.get 0
    i32.load offset=4
    local.get 1
    call 10
    local.set 3
    local.get 0
    i32.load offset=8
    local.set 4
    local.get 2
    i32.const 2
    i32.eq
    if  ;; label = @1
      local.get 3
      local.get 4
      local.get 1
      call 10
      call 9
      return
    end
    local.get 2
    i32.const 5
    i32.eq
    if  ;; label = @1
      local.get 3
      local.get 4
      local.get 1
      call 10
      call 7
      return
    end
    local.get 2
    local.get 3
    local.get 4
    local.get 1
    call 2)
  (func (;11;) (type 1) (param i32 i32) (result i32)
    (local i32 i32 i32)
    local.get 0
    i32.load
    local.set 2
    local.get 2
    i32.eqz
    if  ;; label = @1
      local.get 0
      return
    end
    local.get 0
    i32.load offset=4
    local.set 3
    local.get 2
    i32.const 1
    i32.eq
    if  ;; label = @1
      i32.const 1
      local.get 1
      i32.const 1
      i32.sub
      local.get 3
      i32.sub
      call 1
      return
    end
    local.get 3
    local.get 1
    call 11
    local.set 3
    local.get 2
    i32.const 2
    i32.eq
    if  ;; label = @1
      local.get 0
      i32.load offset=8
      local.set 4
    else
      local.get 0
      i32.const 1
      local.get 1
      call 1
      call 8
      local.set 4
      local.get 1
      i32.const 1
      i32.add
      local.set 1
    end
    local.get 2
    local.get 3
    local.get 4
    local.get 1
    call 11
    i32.const 0
    call 2)
  (func (;12;) (type 4) (param i32)
    (local i32 i32 i32)
    i32.const 1
    call 0
    local.get 0
    i32.load
    local.tee 1
    i32.store8
    local.get 0
    i32.load offset=4
    local.set 2
    local.get 1
    i32.eqz
    if  ;; label = @1
      local.get 0
      i32.load offset=8
      local.set 3
      local.get 3
      call 0
      local.get 2
      local.get 3
      memory.copy
      i32.const 1
      call 0
      i32.const 0
      i32.store8
      return
    end
    local.get 1
    i32.const 1
    i32.eq
    if  ;; label = @1
      i32.const 4
      call 0
      local.get 2
      i32.store
      return
    end
    local.get 2
    call 12
    local.get 0
    i32.load offset=8
    call 12)
  (func (;13;) (type 1) (param i32 i32) (result i32)
    (local i32 i32 i32)
    local.get 0
    local.get 1
    i32.eq
    if  ;; label = @1
      i32.const 1
      return
    end
    global.get 0
    local.set 2
    local.get 0
    i32.const 0
    call 11
    local.set 0
    local.get 1
    i32.const 0
    call 11
    local.set 1
    global.get 0
    local.set 3
    local.get 0
    call 12
    global.get 0
    local.set 4
    local.get 1
    call 12
    local.get 3
    local.get 4
    local.get 3
    i32.sub
    local.get 4
    global.get 0
    local.get 4
    i32.sub
    call 5
    i32.eqz
    local.get 2
    global.set 0)
  (func (;14;) (type 0) (param i32) (result i32)
    local.get 0
    i32.const 13
    i32.lt_u
    if  ;; label = @1
      i32.const 928
      return
    end
    local.get 0
    i32.const 20
    i32.lt_u
    if  ;; label = @1
      i32.const 931
      return
    end
    local.get 0
    i32.const 38
    i32.lt_u
    if  ;; label = @1
      i32.const 933
      return
    end
    i32.const 937)
  (func (;15;) (type 2) (param i32 i32 i32 i32) (result i32)
    (local i32)
    local.get 3
    call 3
    local.set 4
    loop  ;; label = @1
      local.get 1
      i32.eqz
      if  ;; label = @2
        local.get 4
        return
      end
      local.get 1
      i32.const 1
      i32.sub
      local.set 1
      i32.const 3
      i32.const 4
      local.get 1
      local.get 2
      i32.lt_u
      select
      local.get 0
      local.get 1
      i32.add
      i32.load8_u
      call 3
      local.get 4
      i32.const 0
      call 2
      local.set 4
      br 0 (;@1;)
    end
    unreachable)
  (func (;16;) (type 0) (param i32) (result i32)
    local.get 0
    i32.load8_u
    i32.const 48
    i32.sub)
  (func (;17;) (type 0) (param i32) (result i32)
    (local i32 i32 i32 i32 i32 i32 i32)
    i32.const 512
    local.get 0
    i32.const 1
    i32.sub
    i32.const 6
    i32.mul
    i32.add
    local.set 1
    i32.const 20
    call 0
    local.set 2
    local.get 2
    i32.const 0
    i32.const 0
    call 6
    i32.store
    loop  ;; label = @1
      global.get 2
      local.set 4
      block  ;; label = @2
        loop  ;; label = @3
          global.get 2
          global.get 3
          i32.eq
          if  ;; label = @4
            i32.const 0
            return
          end
          global.get 2
          i32.load8_u
          i32.eqz
          br_if 1 (;@2;)
          global.get 2
          i32.const 1
          i32.add
          global.set 2
          br 0 (;@3;)
        end
      end
      local.get 3
      i32.const 1
      i32.add
      local.set 3
      local.get 2
      local.get 3
      i32.const 2
      i32.shl
      i32.add
      local.get 4
      global.get 2
      local.get 4
      i32.sub
      call 6
      i32.store
      global.get 2
      i32.const 1
      i32.add
      global.set 2
      local.get 3
      local.get 1
      call 16
      i32.lt_u
      br_if 0 (;@1;)
    end
    local.get 0
    call 14
    local.set 5
    local.get 1
    i32.const 2
    i32.add
    call 16
    local.set 6
    local.get 2
    i32.const 0
    i32.const 0
    i32.const 0
    call 2
    local.set 7
    local.get 5
    local.get 1
    i32.const 1
    i32.add
    call 16
    local.get 6
    local.get 1
    i32.load8_u offset=3
    call 15
    local.get 7
    call 10
    local.get 5
    local.get 6
    i32.const 0
    local.get 1
    i32.load8_u offset=4
    call 15
    local.get 7
    call 10
    call 1)
  (func (;18;) (type 1) (param i32 i32) (result i32)
    (local i32)
    local.get 0
    i32.load offset=4
    local.set 2
    local.get 2
    i32.load
    i32.const 4
    i32.ne
    if  ;; label = @1
      i32.const 0
      return
    end
    local.get 2
    i32.load offset=4
    local.get 1
    i32.load offset=4
    call 13
    i32.eqz
    if  ;; label = @1
      i32.const 0
      return
    end
    local.get 0
    i32.load
    local.get 1
    i32.load
    call 9
    local.get 2
    local.get 1
    i32.load
    call 8
    call 1)
  (func (;19;) (type 0) (param i32) (result i32)
    global.get 1
    global.set 0
    i32.const 0
    global.set 4
    local.get 0
    call 0
    global.get 0
    global.set 3)
  (func (;20;) (type 5) (result i32)
    global.get 4)
  (func (;21;) (type 5) (result i32)
    (local i32 i32 i32 i32 i32 i32)
    global.get 3
    global.set 0
    global.get 1
    global.set 2
    i32.const 0
    global.set 4
    block  ;; label = @1
      loop  ;; label = @2
        global.get 2
        global.get 3
        i32.eq
        br_if 1 (;@1;)
        global.get 2
        i32.load8_u
        local.set 1
        global.get 2
        i32.const 1
        i32.add
        global.set 2
        local.get 1
        if  ;; label = @3
          local.get 1
          i32.const 67
          i32.gt_u
          if  ;; label = @4
            i32.const 0
            return
          end
          local.get 1
          call 17
          local.set 3
        else
          local.get 0
          i32.eqz
          if  ;; label = @4
            i32.const 0
            return
          end
          local.get 0
          i32.load
          local.set 2
          local.get 0
          i32.load offset=4
          local.set 0
          local.get 0
          i32.eqz
          if  ;; label = @4
            i32.const 0
            return
          end
          local.get 0
          i32.load
          local.get 2
          call 18
          local.set 3
          local.get 0
          i32.load offset=4
          local.set 0
        end
        local.get 3
        i32.eqz
        if  ;; label = @3
          i32.const 0
          return
        end
        local.get 3
        local.get 0
        call 1
        local.set 0
        br 0 (;@2;)
      end
    end
    local.get 0
    i32.eqz
    if  ;; label = @1
      i32.const 0
      return
    end
    local.get 0
    i32.load offset=4
    if  ;; label = @1
      i32.const 0
      return
    end
    local.get 0
    i32.load
    local.set 3
    local.get 3
    i32.load offset=4
    i32.const 0
    call 11
    local.set 4
    local.get 3
    i32.load
    i32.const 0
    call 11
    local.set 3
    global.get 0
    local.set 5
    local.get 3
    call 12
    local.get 4
    call 12
    global.get 0
    local.get 5
    i32.sub
    global.set 4
    local.get 5)
  (memory (;0;) 1)
  (global (;0;) (mut i32) (i32.const 2048))
  (global (;1;) (mut i32) (i32.const 0))
  (global (;2;) (mut i32) (i32.const 0))
  (global (;3;) (mut i32) (i32.const 0))
  (global (;4;) (mut i32) (i32.const 0))
  (export "memory" (memory 0))
  (export "prepare" (func 19))
  (export "size" (func 20))
  (export "run" (func 21))
  (start 4)
  (data (;0;) (i32.const 512) "100AZ 232xr 320Ce 321Ce 211BZ 210Bo 233xB 330Ce 322CZ 331Ce 332Ca 333CZ 12201 1201a 1211a 1221A 220Ba 221Ba 222BZ 24413 2403m 2413m 2423m 2433b 2443A 340Cm 341Cm 342Cm 343Cv 344CZ 320Co 321Co 322CZ 330Ca 331Ca 332Ca 333CZ 366fg 360gs 361gs 362gs 363gs 364gw 365gj 366gC 430Dh 431Dh 432Dh 433DZ 440Ds 441Ds 442Ds 443Ds 444DZ 450Ds 451Ds 452Ds 453Ds 454Dk 455DZ 460Ds 461Ds 462Ds 463Ds 464Dk 465Da 466DZ ")
  (data (;1;) (i32.const 928) "AF1A0AB11AFGHQ4")
  (data (;2;) (i32.const 1024) "0B>=F110@C>>=G220@21@0@>>=H330@>=Q10@=x20@x@=f30@x@=gAZ+=aaZ+=eBZ+=vAv+=mCZ+=cavc++=sAB+=rZZ+=oBA+=baBC++=wAC+=javZ++=hav+=k\00"))

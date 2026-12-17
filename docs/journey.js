// The scroll distance is the clock. No wheel handlers or scroll locking.
(() => {
  const root = document.querySelector(".journey");
  const canvas = root.querySelector("canvas");
  const ctx = canvas.getContext("2d");
  if (!ctx) return;
  const caption = root.querySelector(".caption");
  const diagram = root.querySelector(".diagram");
  const wires = [...diagram.querySelectorAll("path")];
  const motion = matchMedia("(prefers-reduced-motion: no-preference)");
  const clamp = x => Math.min(1, Math.max(0, x));
  function ease(x) {
    const t = clamp(x);
    return t*t*(3-2*t);
  }

  // Elliptic level sets of f(u,v) = (u² + 4v²)/2, projected orthographically.
  const angles = Array.from({length:161}, (_, i) => {
    const a = i*Math.PI/80;
    return [Math.cos(a), Math.sin(a)/2];
  });
  const orbit = [[2.8, -.96]];
  for (let i=0; i<13; i++) {
    const [u,v] = orbit[i];
    orbit.push([u-u/4, v-4*v/4]); // Gradient step with L = 4.
  }

  function glow(ctx,x,y,r,color) {
    const gradient = ctx.createRadialGradient(x,y,0,x,y,r);
    gradient.addColorStop(0,color);
    gradient.addColorStop(1,"transparent");
    ctx.fillStyle = gradient;
    ctx.fillRect(x-r,y-r,r*2,r*2);
  }

  function landscape(ctx,t, mouseX, mouseY, step) {
    const spin = -.46 + .82*Math.sin(t*1.37) - .24*t + .18*mouseX;
    const tilt = .53 + .86*ease((t-.35)/1.65) - .68*ease(t-2) + .085*mouseY;
    const scale = 91 + 4*Math.sin(t*1.9);
    const cs = Math.cos(spin), sn = Math.sin(spin);
    const lift = 35*Math.cos(tilt), depth = scale*Math.sin(tilt);
    const extent = 3.64*depth*Math.hypot(sn,.5*cs);
    const center = Math.max(301 + 116*Math.cos(tilt), 3.64**2*lift/2 + extent + 20);
    const X = (u,v) => 360 + (cs*u-sn*v)*scale;
    const Y = (u,v) => center+(sn*u+cs*v)*depth - (u*u+4*v*v)*lift/2;
    ctx.clearRect(0,0,720,600);
    glow(ctx,360,center-80,324,"#143785b0");
    glow(ctx,360,center,134,"#00cbff4d");

    // A faint projected coordinate plane under the bowl.
    ctx.lineWidth = .8;
    ctx.strokeStyle = "#7ca7ec27";
    ctx.beginPath();
    for (let i=-10; i<=10; i++) {
      const a = i*.3;
      const b = Math.sqrt(9-a*a);
      ctx.moveTo(X(a,-b),center+(sn*a-cs*b)*depth);
      ctx.lineTo(X(a,b),center+(sn*a+cs*b)*depth);
      ctx.moveTo(X(-b,a),center+(-sn*b+cs*a)*depth);
      ctx.lineTo(X(b,a),center+(sn*b+cs*a)*depth);
    }
    ctx.stroke();

    const ramp = ctx.createLinearGradient(0,36,0,center+60);
    ramp.addColorStop(0,"#998aff");
    ramp.addColorStop(.4,"#568cff");
    ramp.addColorStop(.76,"#54caff");
    ramp.addColorStop(1,"#95fff1");
    ctx.strokeStyle = ramp;
    ctx.globalCompositeOperation = "lighter";
    const radius = 3.64;
    for (let i=1; i<=88; i++) {
      const r = radius*Math.sqrt(i/88);
      ctx.lineWidth = i%8 === 0 ? 1.5 : .85;
      ctx.globalAlpha = i%8 === 0 ? .75 : .26+.12*Math.sin(r*10+t*5);
      ctx.beginPath();
      for (const [a,b] of angles) ctx.lineTo(X(r*a,r*b),Y(r*a,r*b));
      ctx.closePath();
      ctx.stroke();
    }
    ctx.globalAlpha = .22;
    ctx.lineWidth = .8;
    ctx.beginPath();
    for (let i=0; i<160; i+=2) {
      const [a,b] = angles[i];
      ctx.moveTo(360, center);
      for (let j=1; j<=32; j++) {
        const r = radius*j/32;
        ctx.lineTo(X(a*r,b*r),Y(a*r,b*r));
      }
    }
    ctx.stroke();
    ctx.globalAlpha = 1;
    ctx.globalCompositeOperation = "source-over";

    const k = Math.floor(step);
    const [u,v] = orbit[k], [nextU,nextV] = orbit[k+1];
    const a = u+(nextU-u)*(step-k), b = v+(nextV-v)*(step-k);
    ctx.lineWidth = 3;
    ctx.lineCap = "round";
    ctx.strokeStyle = "#ffcf86";
    ctx.shadowColor = "#ff9e3d";
    ctx.shadowBlur = 10;
    ctx.beginPath();
    for(let i=0; i<=k; i++) {
      const [px,py] = orbit[i];
      ctx.lineTo(X(px,py),Y(px,py));
    }
    ctx.lineTo(X(a,b),Y(a,b));
    ctx.stroke();
    ctx.shadowBlur = 0;
    ctx.fillStyle = "#ffe5ae";
    for(let i=0; i<=k; i++) {
      ctx.beginPath();
      ctx.arc(X(...orbit[i]),Y(...orbit[i]),i===0 ? 5 : 3.5,0,Math.PI*2);
      ctx.fill();
    }
    glow(ctx,X(a,b),Y(a,b),42,"#ff9b37d4");
    ctx.beginPath();
    ctx.arc(X(a,b),Y(a,b),6,0,Math.PI*2);
    ctx.fillStyle = "#fff7d8";
    ctx.fill();
    ctx.font = "italic 23px Georgia, serif";
    ctx.fillText("x₀",X(...orbit[0])+13,Y(...orbit[0])-7);
    ctx.fillText("x*",335,center+45);

  }

  const prompt = document.getElementById("prompt").textContent;
  const panels = [...root.querySelectorAll(".window, .diagram, .terminal")];
  const typed = root.querySelector(".typed");
  // Reserve the full message height so typing never shifts the composer.
  const spacer = document.createElement("p");
  spacer.className = "prompt-size";
  spacer.textContent = prompt;
  typed.before(spacer);
  const obligations = [...root.querySelectorAll(".plan li")];
  const bars = [...root.querySelectorAll(".test-bars div")];
  let mouseX = 0, mouseY = 0, targetX = 0, targetY = 0;
  let lastSurface = -1;
  function showAudit(t) {
    // The prompt and the reproduction section share one copyable source.
    const count = Math.floor(prompt.length * clamp((t-.43)/.55));
    if (typed.textContent.length!==count) typed.textContent = prompt.slice(0,count);
    panels.forEach((panel,i) => {
      const delta = Math.min(t,5)-i-1;
      const opacity = i===0 && t<1 ? ease((t-.34)/.24) :
        Math.round(Math.min(t,5))===i+1 ? 1-.65*ease((Math.abs(delta)-.31)/.19) : 0;
      panel.style.opacity = opacity;
      panel.style.transform = 'translateY('+(-delta*46)+'px)';
    });
    obligations.forEach((item,i) => {
      item.style.opacity = .22+.78*ease((t-1.52-.14*i)/.19);
    });
    bars.forEach((bar,i) => {
      bar.style.scale = '1 '+ease((t-2.51-i*.09)/.27);
    });
    wires.forEach((path,i) => path.style.strokeDashoffset = 1-ease((t-3.48-i*.065)/.19));
    const fade = ease((t-.05)/.75);
    caption.style.opacity = 1-ease(t/.36);
    canvas.style.opacity = 1-.9*fade;
    canvas.style.scale = 1+.24*fade;
    mouseX += (targetX-mouseX)*.16;
    mouseY += (targetY-mouseY)*.16;
    if (Math.abs(mouseX-targetX)+Math.abs(mouseY-targetY)<.003) {
      mouseX=targetX; mouseY=targetY;
    } else requestDraw();
    const time = Math.min(t,1)*1.9;
    // Preview the path, rewind, then take gradient steps.
    const step = 9*(1-ease(time)) + 12*clamp((time-1)/2.42);
    if(time!==lastSurface || t<1) landscape(ctx,time,mouseX,mouseY,step);
    lastSurface = time;
  }

  const loops = document.getElementById("loops");
  function bindChoice(id, update) {
    const buttons = [...document.getElementById(id).querySelectorAll("button")];
    let current = -1, manual = false;
    function select(index) {
      if (index===current) return;
      current = index;
      buttons.forEach((option,i) => option.setAttribute("aria-pressed",i===index));
      update(index);
    }
    buttons.forEach((button,index) => button.addEventListener("click", () => {
      manual = true;
      select(index);
    }));
    select(0);
    // Scrub both ways. A visitor's explicit choice wins until they leave this loop.
    return (active,second) => {
      if (!active) manual = false;
      else if (!manual) select(second ? 1 : 0);
    };
  }

  // Keep the same position for each triple in both views of the Python test.
  const grid = loops.querySelector(".sample-grid");
  const samples = [];
  for (let a=0; a<=4; a++) {
    for (let b=0; b<=4; b++) {
      for (let c=0; c<=4; c++) {
        const marker = document.createElement("span");
        const fails = 3*c > a+b+c;
        marker.classList.toggle("fails",fails);
        marker.title = '('+[a,b,c].join(', ')+') '+(fails ? 'fails' : 'passes');
        grid.append(marker);
        samples.push({marker,fails,ordered:a>=b && b>=c});
      }
    }
  }
  const showTriples = bindChoice("triple-filter", orderedOnly => {
    let total = 0, failures = 0;
    for (const sample of samples) {
      const included = !orderedOnly || sample.ordered;
      sample.marker.classList.toggle("excluded",!included);
      if (!included) continue;
      total++;
      if (sample.fails) failures++;
    }
    const count = failures+' of '+total;
    loops.querySelector(".result").textContent = orderedOnly
      ? count+' fail. Every earlier term is at least the last, so the mean is too.'
      : count+' fail (orange squares). In (1, 1, 4), the last value is twice the mean.';
  });
  const comparisons = loops.querySelectorAll(".scope p");
  const showScope = bindChoice("scope-filter", selected => {
    comparisons.forEach((p,index) => p.hidden = index!==selected);
  });

  const orbits = [...loops.querySelectorAll(".orbit")];
  function showLoops(t,active) {
    // Pull back to reveal the enclosing loop. Dotted outlines denote future work.
    loops.dataset.level = active+1;
    showTriples(active===0, t>.21);
    showScope(active===1, t>1.08);
    const zoom = 1.54-.32*ease(t)-.22*ease(t-1);
    loops.querySelector(".orbits").style.transform = 'scale('+zoom+')';
    orbits.forEach((orbit,i) => {
      const progress = ease((t-i+.33)/.83);
      orbit.style.opacity = i===active ? 1 : i<active ? .72 : .35*ease(t-i+.8);
      orbit.querySelector(".trail").style.strokeDashoffset = 1-progress;
      const angle = (i===1 ? -1 : 1) * (progress*360);
      orbit.querySelector(".bead").setAttribute("transform","rotate("+angle+" 280 280)");
    });
  }

  // The proof record reuses the opening trajectory and its exact iterates.
  const experiment = document.querySelector(".experiment");
  const plot = experiment.querySelector("canvas");
  const plotCtx = plot.getContext("2d");
  const slider = experiment.querySelector("input");
  let exploring = false, lastK = 0;
  function drawExample() {
    if (!exploring && motion.matches) {
      const progress = clamp(1-experiment.getBoundingClientRect().top/innerHeight);
      slider.value = 1+Math.round(6*ease(progress));
    }
    const k = slider.valueAsNumber;
    if (lastK===k) return;
    lastK = k;
    const [u,v] = orbit[k];
    const [u0,v0] = orbit[0];
    const gap = ((u*u+4*v*v)/2).toFixed(4);
    const bound = (4*(u0*u0+v0*v0)/(2*k)).toFixed(4);
    document.getElementById("k-value").value = k;
    document.getElementById("gap-value").value = gap;
    document.getElementById("bound-value").value = bound;
    slider.setAttribute("aria-valuetext", "Step "+k+", gap "+gap+", upper bound "+bound);
    landscape(plotCtx,1.12,0,0,k);
  }
  slider.addEventListener("input",()=>{exploring=true;drawExample()});
  slider.addEventListener("focus",()=>{exploring=true});
  let frame = 0;
  function requestDraw() {
    if (!frame) frame=requestAnimationFrame(() => {
      frame = 0;
      for (const track of tracks) track.draw();
      drawExample();
    });
  }
  // A short or reduced-motion viewport uses the same chapters as manual slides.
  function createTrack(container, render) {
    const screen = container.querySelector(".screen");
    const scenes = [...container.querySelectorAll(".scene")];
    const steps = [...container.querySelectorAll(".rail button")];
    const end = steps.length-1;
    const duration = end+.5;
    let current=0, length=0, top=0, previous=-1;

    function draw() {
      const t = length ? clamp((scrollY-top)/length)*duration : current;
      if (previous === t && (container !== root || (mouseX===targetX && mouseY===targetY))) return;
      const active = Math.min(end,Math.round(t));
      if (previous!==t) {
        previous = t;
        current = active;
        const position = t<=end ? t : end+2*(t-end);
        container.style.setProperty("--position",position/steps.length);
        scenes.forEach((el,i) => {
          const offset = Math.min(t,end)-i;
          el.style.opacity = i===active ? 1-.35*ease((Math.abs(offset)-.29)/.21) : 0;
          el.style.transform = 'translateY('+(-offset*32)+'px)';
          el.inert = i!==active;
          if(i===active) steps[i].setAttribute("aria-current","step");
          else steps[i].removeAttribute("aria-current");
        });
      }
      render(t,active);
    }

    function measure() {
      const navHeight = document.querySelector("nav.top").offsetHeight;
      top = container.getBoundingClientRect().top + scrollY - navHeight;
      length = getComputedStyle(screen).position==="sticky"
        ? Math.max(0,container.clientHeight-screen.offsetHeight) : 0;
      previous = -1;
      const start = container.querySelector(".start");
      if(start) start.firstChild.nodeValue = length ? "Scroll through the audit " : "Start the audit ";
    }
    function seek(i) {
      if (length) window.scrollTo({top:top+length*i/duration,behavior:"smooth"});
      else {
        current=i;
        requestDraw();
        if (scrollY>top+1) container.scrollIntoView({behavior:"instant"});
      }
    }
    container.classList.add("ready");
    steps.forEach((button,i) => button.addEventListener("click",()=>seek(i)));
    container.querySelector(".start")?.addEventListener("click",()=>seek(1));
    return {measure,draw,seek};
  }

  const tracks = [createTrack(root,showAudit),createTrack(loops,showLoops)];
  document.querySelectorAll('a[href="#walkthrough"]').forEach(link => link.addEventListener("click", () => {
    if (getComputedStyle(root.querySelector(".screen")).position!=="sticky") tracks[0].seek(0);
  }));
  function measureAll() {
    tracks.forEach(track=>track.measure());
    const ratio = Math.min(2,devicePixelRatio);
    canvas.width = 720*ratio;
    canvas.height = 600*ratio;
    ctx.setTransform(ratio,0,0,ratio,0,0);
    plot.width = 720*ratio;
    plot.height = 600*ratio;
    plotCtx.setTransform(ratio,0,0,ratio,0,0);
    lastK = 0;
    lastSurface=-1;
    requestDraw();
  }
  root.addEventListener("pointermove",event => {
    if(!motion.matches || event.pointerType!=="mouse" || root.querySelector(".opening").inert) return;
    targetX=event.clientX/innerWidth*2-1;
    targetY=event.clientY/innerHeight*2-1;
    requestDraw();
  });
  root.addEventListener("pointerleave",()=>{targetX=targetY=0;requestDraw()});
  addEventListener("scroll",requestDraw,{passive:true});
  const observer = new ResizeObserver(measureAll);
  observer.observe(root);
  observer.observe(loops);
  measureAll();
})();
